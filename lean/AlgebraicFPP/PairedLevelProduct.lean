import AlgebraicFPP.OrthogonalLevelProjection
import AlgebraicFPP.OrthogonalBlockSum

/-! A single nonzero pair of eigenspaces in an arbitrary orthogonal centralizer. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
namespace ClassicalFPP.CompactFactor
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [Fintype I] [DecidableEq I]
  {o : J → J} {s : Set J} {d : J → ℂ} {a : ℂ} {j : I → J}
local notation "L₀" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)

namespace PairedLevel
variable (E : PairedLevel o s d a j)
variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
  (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
  (H : g) (hd : (φ H).val = diagonal d)

variable (T : LieSubalgebra ℂ g) (hT : ∀ X, X ∈ T ↔ ⁅X,H⁆ = 0)
local notation "M" => Matrix I I ℂ
local notation "W" => block φ sᶜ H
local notation "e₀" => E.equiv φ H hd

include E in
theorem support_opposite (i : J) : o i ∈ s ↔ i ∈ s := by
  rw [E.support,E.support,E.odd]
  constructor
  · rintro (h|h)
    · exact Or.inr (by rw [← h,neg_neg])
    · exact Or.inl (neg_inj.mp h)
  · rintro (h|h) <;> simp [h]

include E in
theorem support_level (i k : J) (h : d i = d k) : i ∈ s ↔ k ∈ s := by
  rw [E.support,E.support,h]

def matrixProduct : ((M) × (W)) ≃ₗ⁅ℂ⁆ T :=
  LieEquiv.ofBijective (join φ s H T hT (e₀).symm)
    (join_bijective φ s H T hT (e₀).symm E.involutive E.support_opposite d hd E.support_level)

local notation "L" => E.matrixProduct φ H hd T hT

theorem matrixProduct_apply (A : M) (Y : W) :
    ((L) (A,Y)).val = ((e₀).symm A).val + Y.val := rfl

theorem matrixProduct_entry (X : T) (i k : I) :
    ((L).symm X).1 i k = (φ X.val).val (j i) (j k) := by
  obtain ⟨⟨A,Y⟩,rfl⟩ := (L).surjective X
  have hz : (φ Y.val).val (j i) (j k) = 0 := by
    by_contra h
    exact (Y.property.1 _ _ h).1 ((E.support _).mpr (Or.inl (E.eigen i)))
  change ((L).symm ((L) (A,Y))).1 i k = (φ ((L) (A,Y)).val).val (j i) (j k)
  rw [LieEquiv.symm_apply_apply,matrixProduct_apply,map_add]
  change A i k = (φ ((e₀).symm A).val).val (j i) (j k) + (φ Y.val).val (j i) (j k)
  rw [hz,add_zero,← E.equiv_apply φ H hd,LieEquiv.apply_symm_apply]

theorem matrixProduct_axis (X : T) (hX : Supported s (φ X.val).val)
    (A : M) (hA : ∀ i k, (φ X.val).val (j i) (j k) = A i k) :
    X = (L) (A,0) := by
  let x : block φ s H := ⟨X.val,hX,(hT _).mp X.property⟩
  have hx : (e₀) x = A := Matrix.ext fun i k ↦ hA i k
  apply Subtype.ext
  rw [matrixProduct_apply,← hx,LieEquiv.symm_apply_apply]
  exact (add_zero X.val).symm

end PairedLevel
end ClassicalFPP.CompactFactor

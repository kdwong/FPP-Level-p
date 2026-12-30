import ClassicalFPP.PairedLevelUnits
import AlgebraicFPP.OrthogonalBlockDecomposition

/-! A nonzero pair of eigenspaces contributes a general linear factor to the centralizer. -/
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
local notation "R" => orthogonalPairingRootVector o (PairedLevel.involutive E)
variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
  (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
  (H : g) (hd : (φ H).val = diagonal d)
local notation "U" => block φ s H

include hd in
theorem commute (X : U) : ⁅(φ X.val).val,diagonal d⁆ = 0 :=
  (centralizer_coordinates φ H d hd _).mp X.property.2

/-- Restriction of an element of the centralizer to the labelled eigenspace. -/
def restrict : (U) →ₗ⁅ℂ⁆ Matrix I I ℂ where
  toFun X := (φ X.val).val.submatrix j j
  map_add' X Y := by
    change (φ (X.val + Y.val)).val.submatrix j j = _
    rw [map_add]
    rfl
  map_smul' z X := by
    change (φ (z • X.val)).val.submatrix j j = _
    rw [map_smul]
    rfl
  map_lie' {X Y} := by
    change (φ ⁅X.val,Y.val⁆).val.submatrix j j =
      ⁅(φ X.val).val.submatrix j j,(φ Y.val).val.submatrix j j⁆
    rw [φ.map_lie]
    change (⁅(φ X.val).val,(φ Y.val).val⁆).submatrix j j = _
    have sub (A B : Matrix J J ℂ) : (A-B).submatrix j j =
        A.submatrix j j - B.submatrix j j := rfl
    rw [Ring.lie_def,Ring.lie_def,sub,E.submatrix_mul (commute φ H hd X),
      E.submatrix_mul (commute φ H hd Y)]

local notation "r₁" => PairedLevel.restrict E φ H hd

theorem injective_restrict : Function.Injective (r₁) := by
  intro X Y he
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply φ.injective
  change φ (X-Y).val = φ 0
  rw [map_zero]
  apply E.vanishing _ (X-Y).property.1 (commute φ H hd (X-Y))
  change (r₁) (X-Y) = 0
  rw [map_sub,he,sub_self]

theorem surjective_restrict : Function.Surjective (r₁) := by
  intro M
  rcases isEmpty_or_nonempty I with he|hn
  · letI := he
    exact ⟨0,by ext i; exact isEmptyElim i⟩
  letI := hn
  refine Matrix.induction_on M ?_ ?_
  · rintro X Y ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,map_add _ _ _⟩
  intro i k c
  let Z := R (j i) (j k)
  have hm : φ.symm Z ∈ (U) := by
    refine ⟨?_,?_⟩
    · rw [φ.apply_symm_apply]
      exact E.supported_unit i k
    rw [centralizer_coordinates φ H d hd,φ.apply_symm_apply]
    exact E.central_unit i k
  let x : U := ⟨_,hm⟩
  have hx : (r₁) x = single i k 1 := by
    change (φ (φ.symm Z)).val.submatrix j j = _
    rw [φ.apply_symm_apply]
    exact E.restrict_unit _ _
  exact ⟨c • x,by rw [map_smul,hx,smul_single,smul_eq_mul,mul_one]⟩

/-- The inverse acts by the negative transpose on the opposite eigenspace. -/
def equiv : (U) ≃ₗ⁅ℂ⁆ Matrix I I ℂ :=
  LieEquiv.ofBijective (r₁) ⟨E.injective_restrict φ H hd, E.surjective_restrict φ H hd⟩

theorem equiv_apply (X : U) (i k : I) :
    E.equiv φ H hd X i k = (φ X.val).val (j i) (j k) := rfl

end PairedLevel

end ClassicalFPP.CompactFactor

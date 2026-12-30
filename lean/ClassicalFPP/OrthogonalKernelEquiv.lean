import ClassicalFPP.OrthogonalSubmatrix
import ClassicalFPP.SectionEightExtendsBlock
import AlgebraicFPP.OrthogonalBlockDecomposition

/-! The orthogonal Lie algebra of the kernel of a diagonal grading element. -/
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
  {o : J → J} {p : I → I} {j : I → J}
  (ho : Function.Involutive o) (hp : Function.Involutive p)
  (hj : Function.Injective j) (hjp : ∀ i, j (p i) = o (j i))
local notation "L₀" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)
local notation "L₁" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix p)

open SectionEight

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
    (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)) (H : g)
local notation "U" => block φ (Set.range j) H

/-- Restriction of the first summand to its paired coordinate space. -/
def kernelRestriction : (U) →ₗ⁅ℂ⁆ L₁ where
  toFun X := ⟨(φ X.val).val.submatrix j j,submatrix_skew ho hp hjp _⟩
  map_add' X Y := by
    apply Subtype.ext
    change (φ (X.val + Y.val)).val.submatrix j j = _
    rw [map_add]
    rfl
  map_smul' z X := by
    apply Subtype.ext
    change (φ (z • X.val)).val.submatrix j j = _
    rw [map_smul]
    rfl
  map_lie' {X Y} := by
    apply Subtype.ext
    change (φ ⁅X.val,Y.val⁆).val.submatrix j j =
      ⁅(φ X.val).val.submatrix j j,(φ Y.val).val.submatrix j j⁆
    rw [φ.map_lie]
    change (⁅(φ X.val).val,(φ Y.val).val⁆).submatrix j j = _
    have sub (A B : Matrix J J ℂ) : (A-B).submatrix j j =
        A.submatrix j j - B.submatrix j j := rfl
    rw [Ring.lie_def,Ring.lie_def,sub,supported_submatrix_mul hj X.property.1,
      supported_submatrix_mul hj Y.property.1]

local notation "r" => kernelRestriction ho hp hj hjp φ H

theorem restriction_extends (X : U) :
    ExtendsBlock j ((r) X).val (φ X.val).val :=
  ⟨fun _ _ ↦ rfl,X.property.1⟩

theorem restriction_injective : Function.Injective (r) := by
  intro X Y h
  have he := restriction_extends ho hp hj hjp φ H X
  rw [h] at he
  exact Subtype.ext (φ.injective (Subtype.ext
    (he.unique (restriction_extends ho hp hj hjp φ H Y))))

variable (d : J → ℂ) (hd : (φ H).val = diagonal d)
  (hz : ∀ i, d (j i) = 0)

include hd hz in
theorem restriction_surjective [Nonempty I] : Function.Surjective (r) := by
  intro X
  obtain ⟨Y,hy,hx⟩ := supported_preimage ho hp hj hjp X
  have hm : φ.symm Y ∈ (U) := by
    refine ⟨?_,?_⟩
    · rw [φ.apply_symm_apply]
      exact hy
    rw [centralizer_coordinates φ H d hd,φ.apply_symm_apply,commute_diagonal_iff]
    intro a b h
    obtain ⟨⟨i,rfl⟩,⟨k,rfl⟩⟩ := hy _ _ h
    rw [hz,hz]
  refine ⟨⟨_,hm⟩,Subtype.ext ?_⟩
  change (φ (φ.symm Y)).val.submatrix j j = X.val
  rw [φ.apply_symm_apply,hx]

/-- The whole orthogonal algebra on the kernel of the grading element. -/
def kernelEquiv [Nonempty I] : (U) ≃ₗ⁅ℂ⁆ L₁ :=
  LieEquiv.ofBijective (r) ⟨restriction_injective ho hp hj hjp φ H,
    restriction_surjective ho hp hj hjp φ H d hd hz⟩

end ClassicalFPP.CompactFactor

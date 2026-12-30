import ClassicalFPP.IsotropicRescaling

/-! Diagonal isometries of the paired orthogonal form and their action on root vectors. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.IsotropicRescaling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {J : Type} [Fintype J] [DecidableEq J] (s : J → ℂˣ)
local notation "M" => Matrix J J ℂ

variable (o : J → J) (ho : Function.Involutive o)
  (hs : ∀ i, s (o i) = (s i)⁻¹)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)
local notation "R" => orthogonalPairingRootVector o ho

include hs in
theorem ratio_opposite (i j : J) : ratio s (o j) (o i) = ratio s i j := by
  rw [ratio,hs,hs,inv_div_inv,ratio]

include ho hs in
theorem rescale_mem (X : L) : rescale s X.val ∈ L := by
  rw [mem_orthogonalPairingLieAlgebra_iff o ho]
  intro i j
  rw [rescale_apply,rescale_apply,ratio_opposite s o hs,
    (mem_orthogonalPairingLieAlgebra_iff o ho _).mp X.property i j,mul_neg]

/-- Reciprocal factors on paired basis vectors preserve the form. -/
def paired : L ≃ₗ⁅ℂ⁆ L where
  toFun X := ⟨_,rescale_mem s o ho hs X⟩
  invFun X := ⟨_,rescale_mem s⁻¹ o ho (fun i ↦ by rw [Pi.inv_apply,hs,Pi.inv_apply]) X⟩
  left_inv X := Subtype.ext (rescale_cancel s X.val)
  right_inv X := by
    apply Subtype.ext
    change rescale s (rescale s⁻¹ X.val) = X.val
    simpa only [inv_inv] using rescale_cancel s⁻¹ X.val
  map_add' X Y := Subtype.ext (map_add (rescale s) X.val Y.val)
  map_smul' c X := Subtype.ext (map_smul (rescale s) c X.val)
  map_lie' {X Y} := by
    apply Subtype.ext
    change rescale s ⁅X.val,Y.val⁆ = ⁅rescale s X.val,rescale s Y.val⁆
    rw [Ring.lie_def,Ring.lie_def,map_sub,rescale_mul,rescale_mul]

theorem paired_apply (X : L) : (paired s o ho hs X).val = rescale s X.val := rfl

theorem paired_root (i j : J) :
    paired s o ho hs (R i j) = ratio s i j • (R i j) := by
  apply Subtype.ext
  change rescale s (single i j 1 - single (o j) (o i) 1) =
    ratio s i j • (single i j 1 - single (o j) (o i) 1)
  rw [map_sub,rescale_single,rescale_single,ratio_opposite s o hs,smul_sub]

end ClassicalFPP.IsotropicRescaling

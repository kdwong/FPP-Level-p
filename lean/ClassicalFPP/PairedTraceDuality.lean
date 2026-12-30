import ClassicalFPP.PairedMatrixTrace
import ClassicalFPP.DualTraceFamilies

/-! Dual trace families for an orthogonal Lie algebra with a paired basis. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical
namespace ClassicalFPP
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 2450
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J]
  (o : J → J) (ho : Function.Involutive o)
local notation "U" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)
local notation "R" => orthogonalPairingRootVector o ho

theorem paired_matrix_recover (X : U) :
    ∑ p : J × J, (2 * X.val p.2 p.1) • ((1/4 : ℂ) • (R p.2 p.1).val) = X.val := by
  ext i j
  rw [Matrix.sum_apply]
  have eq (p : J × J) :
      (R p.2 p.1).val i j =
        (if p = (j,i) then (1:ℂ) else 0) - (if p = (o i,o j) then 1 else 0) := by
    have h (k l : J) : o k = l ↔ k = o l := by
      constructor
      · rintro rfl
        exact (ho k).symm
      · rintro rfl
        exact ho _
    change (Matrix.single p.2 p.1 (1:ℂ) : Matrix J J ℂ) i j -
      (Matrix.single (o p.1) (o p.2) 1 : Matrix J J ℂ) i j = _
    rcases p with ⟨k,l⟩
    simp [Matrix.single_apply,h,and_comm]
  simp only [Matrix.smul_apply,eq,smul_eq_mul,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [(mem_orthogonalPairingLieAlgebra_iff o ho _).mp X.property i j]
  ring

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]

/-- The paired units and one quarter of their transposes are dual
families for the unnormalized trace form. -/
def pairedTraceFamilies (E : g ≃ₗ⁅ℂ⁆ U) :
    DualTraceFamilies ((U).incl.comp E.toLieHom) (J × J) where
  b p := E.symm (R p.1 p.2)
  d p := (1/4 : ℂ) • E.symm (R p.2 p.1)
  recover X := by
    let L := (U).incl.comp E.toLieHom
    have he (Y : U) : L (E.symm Y) = Y.val := by
      change (E (E.symm Y)).val = _
      rw [E.apply_symm_apply]
    have ht (p : J × J) :
        tracePair L X (E.symm (R p.1 p.2)) = 2 * (E X).val p.2 p.1 := by
      rw [tracePair_symm]
      change (L (E.symm (R p.1 p.2)) * L X).trace = _
      rw [he]
      exact paired_trace_entry o ho _ _ (E X)
    have hin : Function.Injective L := fun _ _ h ↦ E.injective (Subtype.ext h)
    apply hin
    unfold L at ht
    simp only [map_sum,map_smul,he,ht]
    exact paired_matrix_recover o ho (E X)

end ClassicalFPP

import ClassicalFPP.SectionFiveQuaternionicLineMatrix
import Mathlib.Algebra.Group.Subgroup.Ker

/-! The full quaternionic multiplicative group in its prescribed complex line matrices. -/

noncomputable section
open Matrix
open scoped Quaternion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFive

local notation "I" => Fin 1 ⊕ Fin 1

/-- Left multiplication in the prescribed quaternionic coordinates is
a ring homomorphism into two-dimensional complex matrices. -/
def quaternionicLineLeftMatrixHom : ℍ →+* Matrix I I ℂ where
  toFun := quaternionicLineLeftMatrix
  map_zero' := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [quaternionicLineLeftMatrix, Matrix.fromBlocks]
  map_one' := by
    have hone : quaternionComplexCoordinates (1 : ℍ) = (1, 0) := by
      refine Prod.ext rfl ?_
      change (⟨0, -(0 : ℝ)⟩ : ℂ) = 0
      apply Complex.ext <;> norm_num
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [quaternionicLineLeftMatrix, hone, Matrix.fromBlocks, Matrix.one_apply]
  map_add' q r := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [quaternionicLineLeftMatrix, Matrix.fromBlocks, map_add] <;> ring
  map_mul' q r := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [quaternionicLineLeftMatrix, quaternionComplexCoordinates_mul,
        Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type] <;> ring

theorem quaternionicLineLeftMatrix_injective : Function.Injective quaternionicLineLeftMatrix := by
  intro q r h
  apply quaternionComplexCoordinates.injective
  exact Prod.ext
    (congrArg (fun X : Matrix I I ℂ ↦ X (.inl 0) (.inl 0)) h)
    (congrArg (fun X : Matrix I I ℂ ↦ X (.inr 0) (.inl 0)) h)

/-- The defining faithful complex representation of the whole quaternionic
multiplicative group, including its positive real centre. -/
def quaternionicLineGeneralLinear : ℍˣ →* Matrix.GeneralLinearGroup I ℂ :=
  Units.map quaternionicLineLeftMatrixHom.toMonoidHom

theorem quaternionicLineGeneralLinear_injective :
    Function.Injective quaternionicLineGeneralLinear := by
  intro q r h
  apply Units.ext
  exact quaternionicLineLeftMatrix_injective (congrArg Units.val h)

/-- An invertible complex line matrix is a quaternionic defining matrix
if and only if it satisfies the full quaternionic reality equation. -/
theorem quaternionicLineGeneralLinear_range_iff (g : Matrix.GeneralLinearGroup I ℂ) :
    g.val * Matrix.J (Fin 1) ℂ = Matrix.J (Fin 1) ℂ * g.val.map (starRingEnd ℂ) ↔
      ∃ q : ℍˣ, quaternionicLineGeneralLinear q = g := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := (quaternionicLineLeftMatrix_range_iff g.val).mp h
    have hn : q ≠ 0 := by
      intro hz
      have hg : g.val = 0 := hq.symm.trans (by
        rw [hz]
        exact map_zero quaternionicLineLeftMatrixHom)
      exact Units.ne_zero g hg
    exact ⟨Units.mk0 q hn, Units.ext hq⟩
  · rintro ⟨q, hq⟩
    exact (quaternionicLineLeftMatrix_range_iff g.val).mpr
      ⟨q.val, congrArg Units.val hq⟩

/-- The quaternionic real subgroup of the complex general linear line
group; its membership equation is given by the following theorem. -/
def quaternionicLineRealGeneralLinear : Subgroup (Matrix.GeneralLinearGroup I ℂ) :=
  quaternionicLineGeneralLinear.range

theorem quaternionicLineRealGeneralLinear_mem_iff (g : Matrix.GeneralLinearGroup I ℂ) :
    g ∈ quaternionicLineRealGeneralLinear ↔
      g.val * Matrix.J (Fin 1) ℂ = Matrix.J (Fin 1) ℂ * g.val.map (starRingEnd ℂ) :=
  (quaternionicLineGeneralLinear_range_iff g).symm

/-- The full quaternionic multiplicative group and its prescribed
complex defining real subgroup are isomorphic by the defining matrices. -/
def quaternionicLineRealGeneralLinearEquiv : ℍˣ ≃* quaternionicLineRealGeneralLinear :=
  MulEquiv.ofBijective quaternionicLineGeneralLinear.rangeRestrict
    ⟨fun q r h ↦ quaternionicLineGeneralLinear_injective (congrArg Subtype.val h),
      quaternionicLineGeneralLinear.rangeRestrict_surjective⟩

end ClassicalFPP.SectionFive

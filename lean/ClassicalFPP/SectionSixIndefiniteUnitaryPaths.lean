import ClassicalFPP.SectionSixPositiveUnitaryPaths
import ClassicalFPP.SectionSixCompactUnitaryPaths
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Path connectedness of unitary groups of involutive Hermitian forms. -/

noncomputable section
open Matrix Topology Langlands.RealCoveringGroups
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem exists_skewHermitian_log_commuting (U H : Matrix J J ℂ)
    (hU : U ∈ unitary (Matrix J J ℂ)) (hH : star H = H) (hc : Commute U H) :
    ∃ L : Matrix J J ℂ, star L = -L ∧ NormedSpace.exp L = U ∧ Commute L H := by
  obtain ⟨hnormal, hspec⟩ := unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hU
  let f : ℂ → ℂ := fun z ↦ (Complex.arg z : ℂ) * Complex.I
  have hf : ContinuousOn f (spectrum ℂ U) := (Matrix.finite_spectrum U).continuousOn f
  have hcstar : Commute (star U) H := by
    change star U * H = H * star U
    simpa only [star_mul, hH] using (congrArg star hc.eq).symm
  refine ⟨cfc f U, ?_, ?_, hc.cfc hcstar f⟩
  · rw [← cfc_star, ← cfc_neg]
    apply cfc_congr
    intro z _
    simp [f, mul_neg]
  · rw [← CFC.complex_exp_eq_normedSpace_exp (cfc_predicate f U),
      ← cfc_comp Complex.exp f U hnormal Complex.continuous_exp.continuousOn hf]
    calc
      cfc (Complex.exp ∘ f) U = cfc id U := by
        apply cfc_congr
        intro z hz
        have hnorm := CStarRing.norm_of_mem_unitary (hspec hz)
        simpa [Function.comp_def, f, hnorm] using Complex.norm_mul_exp_arg_mul_I z
      _ = U := cfc_id ℂ U hnormal

theorem compact_form_joined_one (H : Matrix J J ℂ) (hHstar : star H = H)
    (k : starFormPreservingUnits H)
    (hk : (k.val : Matrix J J ℂ) ∈ unitary (Matrix J J ℂ)) :
    Joined (1 : starFormPreservingUnits H) k := by
  letI : NormedAlgebra ℚ (Matrix J J ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hkcomm : Commute (k.val : Matrix J J ℂ) H := by
    change (k.val : Matrix J J ℂ) * H = H * (k.val : Matrix J J ℂ)
    calc
      (k.val : Matrix J J ℂ) * H = (k.val : Matrix J J ℂ) *
          (star (k.val : Matrix J J ℂ) * H * (k.val : Matrix J J ℂ)) := by rw [k.property]
      _ = H * (k.val : Matrix J J ℂ) := by
        rw [← mul_assoc, ← mul_assoc, (Unitary.mem_iff.mp hk).2, one_mul]
  obtain ⟨L, hL, hexp, hc⟩ := exists_skewHermitian_log_commuting
    (k.val : Matrix J J ℂ) H hk hHstar hkcomm
  have hunit (t : ℝ) : NormedSpace.exp (t • L) ∈ unitary (Matrix J J ℂ) := by
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff]
    simp only [star_smul, star_trivial, hL, smul_neg]
  have hform (t : ℝ) : star (NormedSpace.exp (t • L)) * H *
      NormedSpace.exp (t • L) = H := by
    rw [mul_assoc, ← ((hc.smul_left t).exp_left).eq, ← mul_assoc,
      (Unitary.mem_iff.mp (hunit t)).1, one_mul]
  let f (t : unitInterval) : starFormPreservingUnits H :=
    ⟨Unitary.toUnits ⟨NormedSpace.exp ((t : ℝ) • L), hunit t⟩, hform t⟩
  refine ⟨{
    toFun := f
    continuous_toFun := ?_
    source' := ?_
    target' := ?_ }⟩
  · apply IsInducing.subtypeVal.continuous_iff.mpr
    apply (Units.isOpenEmbedding_val (R := Matrix J J ℂ)).isEmbedding.continuous_iff.mpr
    exact NormedSpace.exp_continuous.comp (continuous_subtype_val.smul continuous_const)
  · apply Subtype.ext
    apply Units.ext
    change NormedSpace.exp ((0 : ℝ) • L) = 1
    rw [zero_smul, NormedSpace.exp_zero]
  · apply Subtype.ext
    apply Units.ext
    change NormedSpace.exp ((1 : ℝ) • L) = (k.val : Matrix J J ℂ)
    rw [one_smul, hexp]

theorem indefinite_unitary_joined_one (H : Matrix J J ℂ)
    (hHstar : star H = H) (hH : H * H = 1) (g : starFormPreservingUnits H) :
    Joined (1 : starFormPreservingUnits H) g := by
  obtain ⟨k, p, hk, hp, hfactor⟩ := exists_unitary_positive_polar_factors H hHstar hH g
  have h := (compact_form_joined_one H hHstar k hk).mul
    (positive_form_joined_one H hHstar hH p hp)
  simpa only [one_mul, ← hfactor] using h

theorem pathConnectedSpace_indefinite_unitary (H : Matrix J J ℂ)
    (hHstar : star H = H) (hH : H * H = 1) :
    PathConnectedSpace (starFormPreservingUnits H) := by
  refine ⟨⟨1⟩, fun g k ↦ ?_⟩
  exact (indefinite_unitary_joined_one H hHstar hH g).symm.trans
    (indefinite_unitary_joined_one H hHstar hH k)

end ClassicalFPP.SectionSix

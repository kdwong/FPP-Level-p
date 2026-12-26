import ClassicalFPP.SectionSixCliffordLiftNorm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorCliffordGrading
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinNormalizerComparison

/-! Membership of the explicit exterior lift in the original complex
Clifford Spin group. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Classical Pointwise
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

private theorem spinPolarizationForm_polar (n : ℕ)
    (x y : (Fin n → ℂ) × (Fin n → ℂ)) :
    QuadraticMap.polar (spinPolarizationForm n) x y = ∑ i : Fin n, (x.1 i * y.2 i + y.1 i * x.2 i) := by
  have happly (v : (Fin n → ℂ) × (Fin n → ℂ)) :
      spinPolarizationForm n v = ∑ i, v.1 i * v.2 i := by simp [spinPolarizationForm]
  rw [QuadraticMap.polar, happly, happly, happly]
  change (∑ i, (x.1 i + y.1 i) * (x.2 i + y.2 i)) -
    (∑ i, x.1 i * x.2 i) - (∑ i, y.1 i * y.2 i) = _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem spinPolarizationForm_nondegenerate (n : ℕ) : (spinPolarizationForm n).Nondegenerate := by
  letI : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  apply QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  have hk : x ∈ (spinPolarizationForm n).polarBilin.ker := by
    rwa [← QuadraticMap.radical_eq_ker_polarBilin]
  have hz := LinearMap.mem_ker.mp hk
  have hp (y : (Fin n → ℂ) × (Fin n → ℂ)) :
      QuadraticMap.polar (spinPolarizationForm n) x y = 0 := by
    exact congrArg (fun f : Module.Dual ℂ ((Fin n → ℂ) × (Fin n → ℂ)) ↦ f y) hz
  apply Prod.ext <;> funext j
  · change x.1 j = 0
    simpa only [spinPolarizationForm_polar, Pi.zero_apply, zero_mul, add_zero,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      using hp (0, Pi.single j 1)
  · change x.2 j = 0
    simpa only [spinPolarizationForm_polar, Pi.zero_apply, mul_zero, zero_add,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      using hp (Pi.single j 1, 0)

theorem polarizedCliffordLift_even (n : ℕ) (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ) :
    (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) ∈
      CliffordAlgebra.even (spinPolarizationForm n) := by
  let P : Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) := exteriorParity
  let F := spinPolarizationCliffordAction n
  let p := (CliffordAlgebra.involuteEquiv
    (Q := (0 : QuadraticForm ℂ (Fin n → ℂ)))).toLinearEquiv
  have h : F.comp CliffordAlgebra.involute = (p.conjAlgEquiv ℂ).toAlgHom.comp F := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    have hF : F (CliffordAlgebra.ι (spinPolarizationForm n) v) =
        exteriorCreationContraction v.1 (spinPolarizationContraction n v.2) := by
      simp [F, spinPolarizationCliffordAction, cliffordSpinExteriorAction_ι]
    change F (CliffordAlgebra.involute (CliffordAlgebra.ι _ v)) =
      P * F (CliffordAlgebra.ι _ v) * P
    rw [CliffordAlgebra.involute_ι, map_neg, hF]
    apply LinearMap.ext
    intro w
    change -exteriorCreationContraction v.1 (spinPolarizationContraction n v.2) w =
      exteriorParity (exteriorCreationContraction v.1
        (spinPolarizationContraction n v.2) (exteriorParity w))
    rw [exteriorParity_creationContraction]
    exact congrArg (fun x ↦ -exteriorCreationContraction v.1
      (spinPolarizationContraction n v.2) x) (CliffordAlgebra.involute_involute w).symm
  have hinv (x : CliffordAlgebra (spinPolarizationForm n)) :
      spinPolarizationCliffordAction n (CliffordAlgebra.involute x) =
        P * spinPolarizationCliffordAction n x * P :=
    DFunLike.congr_fun h x
  have hmap : (ExteriorAlgebra.map (Matrix.toLin' A.val)).comp
      (CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin n → ℂ)))) =
        (CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin n → ℂ)))).comp
          (ExteriorAlgebra.map (Matrix.toLin' A.val)) := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change ExteriorAlgebra.map (Matrix.toLin' A.val) (CliffordAlgebra.involute
      (ExteriorAlgebra.ι ℂ v)) = CliffordAlgebra.involute
        (ExteriorAlgebra.map (Matrix.toLin' A.val) (ExteriorAlgebra.ι ℂ v))
    simp only [AlgHom.comp_apply, CliffordAlgebra.involute_ι, map_neg, ExteriorAlgebra.map_apply_ι]
  have hcomm : P * spinPolarizationCliffordAction n
        (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) =
      spinPolarizationCliffordAction n (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) * P := by
    apply LinearMap.ext
    intro x
    simp only [Module.End.mul_apply, polarizedCliffordLift_action, map_smul]
    exact congrArg (fun y : ExteriorAlgebra ℂ (Fin n → ℂ) ↦ (z : ℂ)⁻¹ • y)
      (AlgHom.congr_fun hmap x).symm
  have hP : P * P = 1 := by
    apply LinearMap.ext
    intro x
    exact CliffordAlgebra.involute_involute x
  apply (cliffordInvolute_eq_self_iff_mem_even (spinPolarizationForm n) _).mp
  apply (spinPolarizationCliffordEquiv n).injective
  simp only [spinPolarizationCliffordEquiv_apply]
  rw [hinv, hcomm, mul_assoc, hP, mul_one]

theorem polarizedCliffordLift_normalizes (n : ℕ) (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ) :
    ConjAct.toConjAct (polarizedCliffordLift n A z) •
        LinearMap.range (CliffordAlgebra.ι (spinPolarizationForm n)) =
      LinearMap.range (CliffordAlgebra.ι (spinPolarizationForm n)) := by
  let s := polarizedCliffordLift n A z
  have hpair (a b c e : Fin n → ℂ)
      (ha : s.val * CliffordAlgebra.ι (spinPolarizationForm n) (a, 0) =
        CliffordAlgebra.ι (spinPolarizationForm n) (c, 0) * s.val)
      (hb : s.val * CliffordAlgebra.ι (spinPolarizationForm n) (0, b) =
        CliffordAlgebra.ι (spinPolarizationForm n) (0, e) * s.val) :
      s.val * CliffordAlgebra.ι (spinPolarizationForm n) (a, b) =
        CliffordAlgebra.ι (spinPolarizationForm n) (c, e) * s.val := by
    have hab : (a, b) = (a, 0) + (0, b) := by simp
    have hce : (c, e) = (c, 0) + (0, e) := by simp
    rw [hab, hce, map_add, map_add, mul_add, add_mul, ha, hb]
  have hf (u : (Fin n → ℂ) × (Fin n → ℂ)) : ∃ v,
      s.val * CliffordAlgebra.ι (spinPolarizationForm n) u =
        CliffordAlgebra.ι (spinPolarizationForm n) v * s.val := by
    obtain ⟨v, hv⟩ := spinPolarizationContraction_surjective n
      ((spinPolarizationContraction n u.2).comp (Matrix.toLin' (A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val))
    exact ⟨(Matrix.mulVec A.val u.1, v), hpair u.1 u.2 _ v
      (polarizedCliffordLift_creation n A z u.1) (polarizedCliffordLift_annihilator n A z u.2 v hv)⟩
  have hb (v : (Fin n → ℂ) × (Fin n → ℂ)) : ∃ u,
      s.val * CliffordAlgebra.ι (spinPolarizationForm n) u =
        CliffordAlgebra.ι (spinPolarizationForm n) v * s.val := by
    obtain ⟨b, hb⟩ := spinPolarizationContraction_surjective n
      ((spinPolarizationContraction n v.2).comp (Matrix.toLin' A.val))
    have hdual : spinPolarizationContraction n v.2 =
        (spinPolarizationContraction n b).comp (Matrix.toLin' (A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val) := by
      rw [hb, LinearMap.comp_assoc, ← Matrix.toLin'_mul, Units.mul_inv,
        Matrix.toLin'_one, LinearMap.comp_id]
    have htop : Matrix.mulVec A.val (Matrix.mulVec (A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val v.1) = v.1 := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    refine ⟨(Matrix.mulVec (A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val v.1, b), ?_⟩
    have h := hpair _ b _ v.2
      (polarizedCliffordLift_creation n A z (Matrix.mulVec (A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val v.1))
      (polarizedCliffordLift_annihilator n A z b v.2 hdual)
    simpa only [htop] using h
  have heq (u v : (Fin n → ℂ) × (Fin n → ℂ))
      (h : s.val * CliffordAlgebra.ι (spinPolarizationForm n) u =
        CliffordAlgebra.ι (spinPolarizationForm n) v * s.val) :
      ConjAct.toConjAct s • CliffordAlgebra.ι (spinPolarizationForm n) u =
        CliffordAlgebra.ι (spinPolarizationForm n) v := by
    change s.val * CliffordAlgebra.ι (spinPolarizationForm n) u * (s⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) = _
    rw [h, mul_assoc, Units.mul_inv, mul_one]
  apply SetLike.ext
  intro x
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, ⟨u, rfl⟩, hx⟩
    obtain ⟨v, hv⟩ := hf u
    exact ⟨v, (heq u v hv).symm.trans hx⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := hb v
    exact ⟨CliffordAlgebra.ι (spinPolarizationForm n) u, ⟨u, rfl⟩, heq u v hu⟩

/-- The explicit lift belongs to the existing complex Clifford Spin
group when its scalar coordinate squares to the determinant. -/
def polarizedComplexSpinLift (n : ℕ) (hn : 0 < n)
    (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ)
    (hz : (z : ℂ) ^ 2 = (A : Matrix (Fin n) (Fin n) ℂ).det) : spinGroup (spinPolarizationForm n) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨polarizedCliffordLift n A z, ?_⟩
  exact (mem_spinGroup_iff_even_norm_one_normalizes_over_field (spinPolarizationForm n)
    (spinPolarizationForm_nondegenerate n) _).mpr
      ⟨polarizedCliffordLift_even n A z, polarizedCliffordLift_norm_one n A z hz,
        polarizedCliffordLift_normalizes n A z⟩

end ClassicalFPP.SectionSix

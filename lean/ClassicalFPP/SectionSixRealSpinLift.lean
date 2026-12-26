import ClassicalFPP.SectionSixUnitaryCliffordReality

/-! Descent of the explicit unitary Clifford lift to the original
real Clifford Spin group. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Classical Pointwise
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

private theorem realClifford_even_of_involute {M : Type*} [AddCommGroup M] [Module ℝ M]
    (Q : QuadraticForm ℝ M) (x : CliffordAlgebra Q) (h : CliffordAlgebra.involute x = x) :
    x ∈ CliffordAlgebra.even Q := by
  have hx : x ∈ CliffordAlgebra.evenOdd Q 0 ⊔ CliffordAlgebra.evenOdd Q 1 := by
    rw [(CliffordAlgebra.evenOdd_isCompl Q).sup_eq_top]
    trivial
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hx
  have hneg : a + -b = a + b := calc
    _ = CliffordAlgebra.involute a + CliffordAlgebra.involute b := by
      rw [CliffordAlgebra.involute_eq_of_mem_even ha, CliffordAlgebra.involute_eq_of_mem_odd hb]
    _ = CliffordAlgebra.involute (a + b) := (map_add _ _ _).symm
    _ = _ := by rw [he, h]
  have hb' : -b = b := add_left_cancel hneg
  have htwo : (2 : ℝ) • b = 0 := by
    rw [two_smul]
    exact (congrArg (fun z ↦ b + z) hb'.symm).trans (by simp)
  have hb0 : b = 0 := (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  rw [hb0, add_zero] at he
  exact he ▸ ha

theorem realSpinPolarizationClifford_involute (n : ℕ) (d : Fin n → ℝ)
    (a : CliffordAlgebra (realUnitarySpinForm n d)) :
    realSpinPolarizationClifford n d (CliffordAlgebra.involute a) =
      CliffordAlgebra.involute (realSpinPolarizationClifford n d a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap c =>
      rw [CliffordAlgebra.involute.commutes, AlgHom.commutes]
      change (algebraMap ℂ (CliffordAlgebra (spinPolarizationForm n))) (c : ℂ) = _
      exact (CliffordAlgebra.involute.commutes (c : ℂ)).symm
  | ι v => simp only [CliffordAlgebra.involute_ι, map_neg, realSpinPolarizationClifford_ι]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem realPolarized_normalizes (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (u : (CliffordAlgebra (realUnitarySpinForm n d))ˣ)
    (hU : ConjAct.toConjAct (Units.map (realSpinPolarizationClifford n d).toMonoidHom u) •
      LinearMap.range (CliffordAlgebra.ι (spinPolarizationForm n)) =
        LinearMap.range (CliffordAlgebra.ι (spinPolarizationForm n))) :
    ConjAct.toConjAct u • LinearMap.range (CliffordAlgebra.ι (realUnitarySpinForm n d)) =
      LinearMap.range (CliffordAlgebra.ι (realUnitarySpinForm n d)) := by
  let Q := realUnitarySpinForm n d
  let f := realSpinPolarizationClifford n d
  let U := Units.map f.toMonoidHom u
  have hreal (a : CliffordAlgebra Q) : spinPolarizationRealStructure n d hd (f a) = f a :=
    (spinPolarizationRealStructure_fixed_iff n d hd _).mpr ⟨a, rfl⟩
  have hf (v : (Fin n ⊕ Fin n) → ℝ) : ∃ w,
      (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * (u⁻¹ : (CliffordAlgebra Q)ˣ) =
        CliffordAlgebra.ι Q w := by
    have hm := Submodule.smul_mem_pointwise_smul
      (CliffordAlgebra.ι (spinPolarizationForm n) (complexSpinPolarization n d (fun i ↦ (v i : ℂ))))
      (ConjAct.toConjAct U) (LinearMap.range (CliffordAlgebra.ι (spinPolarizationForm n)))
      (LinearMap.mem_range_self _ _)
    rw [hU] at hm
    change (U : CliffordAlgebra (spinPolarizationForm n)) *
      CliffordAlgebra.ι (spinPolarizationForm n) (complexSpinPolarization n d (fun i ↦ (v i : ℂ))) *
        (U⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) ∈ _ at hm
    obtain ⟨w, hw⟩ := hm
    obtain ⟨z, hz⟩ := (complexSpinPolarization_bijective n d hd).surjective w
    have he : CliffordAlgebra.ι (spinPolarizationForm n) (complexSpinPolarization n d z) =
        f ((u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * (u⁻¹ : (CliffordAlgebra Q)ˣ)) := by
      rw [map_mul, map_mul, realSpinPolarizationClifford_ι]
      exact (congrArg (CliffordAlgebra.ι (spinPolarizationForm n)) hz).trans hw
    have hr : spinPolarizationRealStructure n d hd
        (CliffordAlgebra.ι (spinPolarizationForm n) (complexSpinPolarization n d z)) =
      CliffordAlgebra.ι (spinPolarizationForm n) (complexSpinPolarization n d z) := by rw [he]; exact hreal _
    rw [spinPolarizationRealStructure_ι] at hr
    have hzreal : (fun i ↦ starRingEnd ℂ (z i)) = z :=
      (complexSpinPolarization_bijective n d hd).injective
        (clifford_ι_injective_over_field (spinPolarizationForm n) hr)
    have hzre : (fun i ↦ ((z i).re : ℂ)) = z := by
      funext i
      exact Complex.conj_eq_iff_re.mp (congrFun hzreal i)
    refine ⟨fun i ↦ (z i).re, (realSpinPolarizationClifford_injective n d hd) ?_⟩
    rw [realSpinPolarizationClifford_ι, hzre]
    exact he.symm
  let T : Module.End ℝ ((Fin n ⊕ Fin n) → ℝ) :=
    (cliffordVectorProjection Q).comp
      ((LinearMap.mulRight ℝ ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)).comp
        ((LinearMap.mulLeft ℝ (u : CliffordAlgebra Q)).comp (CliffordAlgebra.ι Q)))
  have hT (v : (Fin n ⊕ Fin n) → ℝ) : CliffordAlgebra.ι Q (T v) =
      (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * (u⁻¹ : (CliffordAlgebra Q)ˣ) := by
    obtain ⟨w, hw⟩ := hf v
    change CliffordAlgebra.ι Q (cliffordVectorProjection Q
      ((u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * (u⁻¹ : (CliffordAlgebra Q)ˣ))) = _
    rw [hw, cliffordVectorProjection_ι]
  have hTi : Function.Injective T := by
    intro v w h
    apply clifford_ι_injective Q
    have he := congrArg (CliffordAlgebra.ι Q) h
    rw [hT, hT] at he
    have hh := congrArg (fun a : CliffordAlgebra Q ↦ (u⁻¹ : (CliffordAlgebra Q)ˣ) * a * u) he
    have hundo (a : CliffordAlgebra Q) :
        (u⁻¹ : (CliffordAlgebra Q)ˣ) * ((u : CliffordAlgebra Q) * a *
          (u⁻¹ : (CliffordAlgebra Q)ˣ)) * u = a := by
      calc
        _ = ((u⁻¹ : (CliffordAlgebra Q)ˣ) * (u : CliffordAlgebra Q)) * a *
          ((u⁻¹ : (CliffordAlgebra Q)ˣ) * (u : CliffordAlgebra Q)) := by simp only [mul_assoc]
        _ = a := by rw [Units.inv_mul, one_mul, mul_one]
    simpa only [hundo] using hh
  have hTs := LinearMap.surjective_of_injective hTi
  have heq (v : (Fin n ⊕ Fin n) → ℝ) :
      ConjAct.toConjAct u • CliffordAlgebra.ι Q v = CliffordAlgebra.ι Q (T v) := (hT v).symm
  apply SetLike.ext
  intro x
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, ⟨v, rfl⟩, hx⟩
    exact ⟨T v, (heq v).symm.trans hx⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hTs v
    exact ⟨CliffordAlgebra.ι Q w, ⟨w, rfl⟩, (heq w).trans (congrArg (CliffordAlgebra.ι Q) hw)⟩

/-- Every unitary determinant-square-root pair has an actual lift in
the original real Clifford Spin group in positive complex dimension. -/
theorem exists_original_real_spin_lift (n : ℕ) (hn : 0 < n) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (A : unitarySignatureGroup (Matrix.diagonal d)) (z : ℂˣ)
    (hz : (z : ℂ) ^ 2 = (A.val : Matrix (Fin n) (Fin n) ℂ).det) :
    ∃ s : spinGroup (realUnitarySpinForm n d), realSpinPolarizationUnits n d s =
      polarizedCliffordLift n A.val z := by
  let Q := realUnitarySpinForm n d
  let f := realSpinPolarizationClifford n d
  let S := polarizedCliffordLift n A.val z
  obtain ⟨a, ha⟩ := exists_real_unitary_clifford_lift n d hd A z hz
  have hnorm : CliffordAlgebra.reverse (S : CliffordAlgebra (spinPolarizationForm n)) * S = 1 :=
    polarizedCliffordLift_norm_one n A.val z hz
  have hrev : f (CliffordAlgebra.reverse a) = (S⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) := by
    rw [← realSpinPolarizationClifford_reverse, ha]
    calc
      _ = CliffordAlgebra.reverse (S : CliffordAlgebra (spinPolarizationForm n)) * (S * (S⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ)) := by rw [Units.mul_inv, mul_one]
      _ = _ := by rw [← mul_assoc, hnorm, one_mul]
  have hab : a * CliffordAlgebra.reverse a = 1 := by
    apply realSpinPolarizationClifford_injective n d hd
    rw [map_mul, ha, hrev, map_one, Units.mul_inv]
  have hba : CliffordAlgebra.reverse a * a = 1 := by
    apply realSpinPolarizationClifford_injective n d hd
    rw [map_mul, ha, hrev, map_one, Units.inv_mul]
  let u : (CliffordAlgebra Q)ˣ := ⟨a, CliffordAlgebra.reverse a, hab, hba⟩
  have hu : Units.map f.toMonoidHom u = S := Units.ext ha
  have heven : (u : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q := by
    apply realClifford_even_of_involute
    apply realSpinPolarizationClifford_injective n d hd
    rw [realSpinPolarizationClifford_involute, ha]
    exact CliffordAlgebra.involute_eq_of_mem_even (polarizedCliffordLift_even n A.val z)
  have hQ : Q.Nondegenerate := by
    letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
    apply bot_unique
    intro v hv
    rw [Submodule.mem_bot]
    funext i
    apply Pi.mem_spanSubset_iff.mp hv i
    rcases i with i | i <;> change d i ≠ 0 <;> intro hi <;>
      have h := hd i <;> rw [hi] at h <;> norm_num at h
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmem : (u : CliffordAlgebra Q) ∈ spinGroup Q :=
    (mem_spinGroup_iff_even_norm_one_normalizes Q hQ u).mpr
      ⟨heven, hba, realPolarized_normalizes n d hd u (by rw [hu]; exact polarizedCliffordLift_normalizes n A.val z)⟩
  refine ⟨⟨u.val, hmem⟩, ?_⟩
  apply Units.ext
  exact ha

end ClassicalFPP.SectionSix

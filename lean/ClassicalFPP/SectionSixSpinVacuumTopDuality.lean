import ClassicalFPP.SectionSixSpinLiftCoordinates

/-! Conjugation interchanges the top and vacuum lines in the actual
unitary polarization. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem spinPolarizationRealStructure_smul (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (z : ℂ) (x : CliffordAlgebra (spinPolarizationForm n)) :
    spinPolarizationRealStructure n d hd (z • x) =
      (starRingEnd ℂ z) • spinPolarizationRealStructure n d hd x := by
  let F := CliffordAlgebra.equivOfIsometry (complexSpinPolarizationEquiv n d hd)
  change F (coordinateCliffordRealStructure (Sum.elim d d) (F.symm (z • x))) =
    (starRingEnd ℂ z) • F (coordinateCliffordRealStructure (Sum.elim d d) (F.symm x))
  rw [map_smul, coordinateCliffordRealStructure_smul, map_smul]

theorem spinPolarizationRealStructure_involutive (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) : Function.Involutive (spinPolarizationRealStructure n d hd) := by
  intro x
  let F := CliffordAlgebra.equivOfIsometry (complexSpinPolarizationEquiv n d hd)
  change F (coordinateCliffordRealStructure (Sum.elim d d)
    (F.symm (F (coordinateCliffordRealStructure (Sum.elim d d) (F.symm x))))) = x
  rw [F.symm_apply_apply, coordinateCliffordRealStructure_involutive, F.apply_symm_apply]

theorem spinPolarizationRealStructure_vector (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (u : (Fin n → ℂ) × (Fin n → ℂ)) :
    spinPolarizationRealStructure n d hd (CliffordAlgebra.ι (spinPolarizationForm n) u) =
      CliffordAlgebra.ι (spinPolarizationForm n)
        (fun i ↦ (d i : ℂ) * starRingEnd ℂ (u.2 i),
          fun i ↦ (d i : ℂ) * starRingEnd ℂ (u.1 i)) := by
  obtain ⟨v, rfl⟩ := (complexSpinPolarization_bijective n d hd).surjective u
  rw [spinPolarizationRealStructure_ι]
  congr 1
  apply Prod.ext <;> funext i
  · change starRingEnd ℂ (v (.inl i)) + Complex.I * starRingEnd ℂ (v (.inr i)) =
      (d i : ℂ) * starRingEnd ℂ ((d i : ℂ) * (v (.inl i) - Complex.I * v (.inr i)))
    simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
    have hdC : (d i : ℂ) ^ 2 = 1 := by exact_mod_cast hd i
    linear_combination -(starRingEnd ℂ (v (.inl i)) + Complex.I * starRingEnd ℂ (v (.inr i))) * hdC
  · change (d i : ℂ) * (starRingEnd ℂ (v (.inl i)) - Complex.I * starRingEnd ℂ (v (.inr i))) =
      (d i : ℂ) * starRingEnd ℂ (v (.inl i) + Complex.I * v (.inr i))
    simp [sub_eq_add_neg]

private theorem spinTopVector_mul_generator (n : ℕ) (v : Fin n → ℂ) :
    spinTopVector n * ExteriorAlgebra.ι ℂ v = 0 := by
  have hv : ExteriorAlgebra.ι ℂ v = ExteriorAlgebra.ιMulti ℂ 1 (fun _ ↦ v) := by
    simp [ExteriorAlgebra.ιMulti_apply]
  rw [spinTopVector_eq_ιMulti, hv, ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply AlternatingMap.map_linearDependent
  intro h
  have hc := h.fintype_card_le_finrank
  simp at hc

private theorem spinGenerator_mul_topVector (n : ℕ) (v : Fin n → ℂ) :
    ExteriorAlgebra.ι ℂ v * spinTopVector n = 0 := by
  have hv : ExteriorAlgebra.ι ℂ v = ExteriorAlgebra.ιMulti ℂ 1 (fun _ ↦ v) := by
    simp [ExteriorAlgebra.ιMulti_apply]
  rw [hv, spinTopVector_eq_ιMulti, ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply AlternatingMap.map_linearDependent
  intro h
  have hc := h.fintype_card_le_finrank
  simp at hc

private def spinTopClifford (n : ℕ) : CliffordAlgebra (spinPolarizationForm n) :=
  (spinPolarizationCliffordEquiv n).symm (LinearMap.mulLeft ℂ (spinTopVector n))

private theorem spinTopClifford_action (n : ℕ) (x : ExteriorAlgebra ℂ (Fin n → ℂ)) :
    spinPolarizationCliffordAction n (spinTopClifford n) x = spinTopVector n * x := by
  rw [← spinPolarizationCliffordEquiv_apply]
  exact congrArg (fun f : Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) ↦ f x)
    ((spinPolarizationCliffordEquiv n).apply_symm_apply _)

private theorem spinTopClifford_ne_zero (n : ℕ) : spinTopClifford n ≠ 0 := by
  intro h
  have he := spinTopClifford_action n 1
  rw [h, map_zero, LinearMap.zero_apply, mul_one] at he
  have ht := congrArg (spinTopContraction n) he
  rw [map_zero, spinTopContraction_topVector] at ht
  exact zero_ne_one ht

private theorem spinCreation_mul_topClifford (n : ℕ) (v : Fin n → ℂ) :
    CliffordAlgebra.ι (spinPolarizationForm n) (v, 0) * spinTopClifford n = 0 := by
  apply (spinPolarizationCliffordEquiv n).injective
  simp only [spinPolarizationCliffordEquiv_apply, map_mul, map_zero]
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply, spinTopClifford_action, spinPolarizationCliffordAction_creation,
    LinearMap.mulLeft_apply, ← mul_assoc, spinGenerator_mul_topVector, zero_mul, LinearMap.zero_apply]

private theorem spinLift_mul_topClifford (n : ℕ)
    (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ)
    (hz : (z : ℂ) ^ 2 = (A : Matrix (Fin n) (Fin n) ℂ).det) :
    (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) * spinTopClifford n =
      (z : ℂ) • spinTopClifford n := by
  have hc : (z : ℂ)⁻¹ * (A : Matrix (Fin n) (Fin n) ℂ).det = (z : ℂ) := by
    rw [← hz, pow_two, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero z), one_mul]
  have htop : spinPolarizationCliffordAction n
      (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) (spinTopVector n) =
        (z : ℂ) • spinTopVector n := by rw [polarizedCliffordLift_top, hc]
  have hall (x : ExteriorAlgebra ℂ (Fin n → ℂ)) :
      spinPolarizationCliffordAction n
        (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) (spinTopVector n * x) =
          (z : ℂ) • (spinTopVector n * x) := by
    induction x using CliffordAlgebra.left_induction with
    | algebraMap c =>
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, htop]
        exact smul_comm c (z : ℂ) (spinTopVector n)
    | add x y hx hy => rw [mul_add, map_add, hx, hy, smul_add]
    | ι_mul x v hx =>
        rw [← mul_assoc, spinTopVector_mul_generator, zero_mul, map_zero, smul_zero]
  apply (spinPolarizationCliffordEquiv n).injective
  simp only [spinPolarizationCliffordEquiv_apply, map_mul, map_smul]
  apply LinearMap.ext
  intro x
  simpa only [Module.End.mul_apply, spinTopClifford_action, LinearMap.smul_apply] using hall x

/-- Real conjugation interchanges the top eigenvalue z with the vacuum
eigenvalue conjugate(z) of the explicit Clifford lift. -/
theorem polarizedCliffordLift_realStructure_vacuum (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ)
    (hz : (z : ℂ) ^ 2 = (A : Matrix (Fin n) (Fin n) ℂ).det) :
    spinPolarizationCliffordAction n
      (spinPolarizationRealStructure n d hd (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n))) 1 =
        (starRingEnd ℂ (z : ℂ)) • (1 : ExteriorAlgebra ℂ (Fin n → ℂ)) := by
  let τ := spinPolarizationRealStructure n d hd
  let W := spinTopClifford n
  let F := spinPolarizationCliffordAction n
  have hanni (w : Fin n → ℂ) : CliffordAlgebra.ι (spinPolarizationForm n) (0, w) * τ W = 0 := by
    have h0 : τ (CliffordAlgebra.ι (spinPolarizationForm n) (0, w)) * W = 0 := by
      rw [spinPolarizationRealStructure_vector]
      simp only [Pi.zero_apply, map_zero, mul_zero]
      exact spinCreation_mul_topClifford n _
    have h := congrArg τ h0
    simp only [τ, map_mul, map_zero] at h
    rw [spinPolarizationRealStructure_involutive n d hd _] at h
    exact h
  have hF : F (τ W) ≠ 0 := by
    intro h
    have hτ : τ W = 0 := (spinPolarizationCliffordEquiv n).injective (by
      simpa only [spinPolarizationCliffordEquiv_apply, map_zero] using h)
    exact spinTopClifford_ne_zero n (τ.injective (hτ.trans (map_zero τ).symm))
  obtain ⟨x, hx⟩ : ∃ x, F (τ W) x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hF (LinearMap.ext h)
  obtain ⟨c, hscalar⟩ := (exterior_common_contraction_kernel (Pi.basisFun ℂ (Fin n)) (F (τ W) x)).mp (by
    intro e
    obtain ⟨w, rfl⟩ := spinPolarizationContraction_surjective n e
    have h := congrArg (fun a ↦ F a x) (hanni w)
    simpa only [F, map_mul, Module.End.mul_apply, spinPolarizationCliffordAction_annihilator,
      map_zero, LinearMap.zero_apply] using h)
  have hc : c ≠ 0 := by intro h; exact hx (hscalar.trans (by rw [h, map_zero]))
  have hmul : τ (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) * τ W =
      (starRingEnd ℂ (z : ℂ)) • τ W := by
    have h := congrArg τ (spinLift_mul_topClifford n A z hz)
    simpa only [τ, W, map_mul, spinPolarizationRealStructure_smul] using h
  have h := congrArg (fun a ↦ F a x) hmul
  simp only [map_mul, Module.End.mul_apply, map_smul, LinearMap.smul_apply, hscalar,
    Algebra.algebraMap_eq_smul_one, map_smul] at h
  have hh := congrArg (fun y : ExteriorAlgebra ℂ (Fin n → ℂ) ↦ c⁻¹ • y) h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, mul_comm c⁻¹,
    mul_assoc, mul_inv_cancel₀ hc, mul_one] using hh

end ClassicalFPP.SectionSix

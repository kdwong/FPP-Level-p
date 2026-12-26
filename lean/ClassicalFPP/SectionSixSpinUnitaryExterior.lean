import ClassicalFPP.SectionSixSpinUnitaryPullback

/-! The complete exterior action of the original unitary Spin pullback. -/

noncomputable section
open Module CliffordAlgebra Matrix Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

private def spinCreationCoordinate (n : ℕ) (v : Fin n → ℂ) : (Fin n ⊕ Fin n) → ℂ :=
  Sum.elim (fun i ↦ v i / 2) (fun i ↦ -Complex.I * v i / 2)

private theorem spinCreationCoordinate_polarization (n : ℕ) (d : Fin n → ℝ) (v : Fin n → ℂ) :
    complexSpinPolarization n d (spinCreationCoordinate n v) = (v, 0) := by
  apply Prod.ext <;> funext i
  · change v i / 2 + Complex.I * (-Complex.I * v i / 2) = v i
    linear_combination -(v i / 2) * Complex.I_sq
  · change (d i : ℂ) * (v i / 2 - Complex.I * (-Complex.I * v i / 2)) = 0
    linear_combination ((d i : ℂ) * v i / 2) * Complex.I_sq

private theorem spinCreationCoordinate_realification (n : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    ((complexMatrixRealification X).map (algebraMap ℝ ℂ)) *ᵥ spinCreationCoordinate n v =
      spinCreationCoordinate n (X *ᵥ v) := by
  funext p
  rcases p with i | i
  · change (∑ j : Fin n ⊕ Fin n,
      ((complexMatrixRealification X (.inl i) j : ℝ) : ℂ) * spinCreationCoordinate n v j) =
        (∑ j, X i j * v j) / 2
    rw [Fintype.sum_sum_type, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (X i j).re * (v j / 2) + (-(X i j).im : ℝ) * (-Complex.I * v j / 2) = X i j * v j / 2
    push_cast
    conv_rhs => rw [← Complex.re_add_im (X i j)]
    ring
  · change (∑ j : Fin n ⊕ Fin n,
      ((complexMatrixRealification X (.inr i) j : ℝ) : ℂ) * spinCreationCoordinate n v j) =
        -Complex.I * (∑ j, X i j * v j) / 2
    rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (X i j).im * (v j / 2) + (X i j).re * (-Complex.I * v j / 2) =
      -Complex.I * (X i j * v j) / 2
    conv_rhs => rw [← Complex.re_add_im (X i j)]
    linear_combination ((X i j).im * v j / 2) * Complex.I_sq

theorem spinPolarizationCliffordAction_creation (n : ℕ) (v : Fin n → ℂ) :
    spinPolarizationCliffordAction n (CliffordAlgebra.ι (spinPolarizationForm n) (v, 0)) =
      LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) := by
  rw [spinPolarizationCliffordAction, cliffordSpinExteriorAction_ι]
  simp [exteriorCreationContraction]

theorem realSpinUnitary_creation_conjugation (n : ℕ) (d : Fin n → ℝ)
    (s : realSpinUnitaryPullback n d) (v : Fin n → ℂ) :
    (realSpinPolarizationUnits n d s.val : CliffordAlgebra (spinPolarizationForm n)) *
        CliffordAlgebra.ι (spinPolarizationForm n) (v, 0) *
          ((realSpinPolarizationUnits n d s.val)⁻¹ : (CliffordAlgebra (spinPolarizationForm n))ˣ) =
      CliffordAlgebra.ι (spinPolarizationForm n)
        ((((realSpinUnitaryProjection n d s).val : Matrix (Fin n) (Fin n) ℂ) *ᵥ v), 0) := by
  have h := realSpinPolarization_conjugation n d s.val (spinCreationCoordinate n v)
  rw [← realSpinUnitaryProjection_realification n d s, spinCreationCoordinate_realification,
    spinCreationCoordinate_polarization, spinCreationCoordinate_polarization] at h
  exact h

/-- On the entire exterior algebra, the original real Spin action is
the exterior action of its actual unitary projection times its vacuum scalar. -/
theorem realSpinUnitary_exterior_action (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (s : realSpinUnitaryPullback n d)
    (x : ExteriorAlgebra ℂ (Fin n → ℂ)) :
    spinPolarizationCliffordAction n
        (realSpinPolarizationUnits n d s.val : CliffordAlgebra (spinPolarizationForm n)) x =
      (realSpinUnitaryVacuumCharacter n d hd s : ℂ) •
        ExteriorAlgebra.map (Matrix.toLin'
          ((realSpinUnitaryProjection n d s).val : Matrix (Fin n) (Fin n) ℂ)) x := by
  let F := spinPolarizationCliffordAction n
  let U : (CliffordAlgebra (spinPolarizationForm n))ˣ := realSpinPolarizationUnits n d s.val
  let X : Matrix (Fin n) (Fin n) ℂ := (realSpinUnitaryProjection n d s).val
  let ω : ℂ := realSpinUnitaryVacuumCharacter n d hd s
  have hω : F (U : CliffordAlgebra (spinPolarizationForm n)) 1 =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) ω := by
    let t : realSpinPolarizationNormalizer n d :=
      ⟨s.val, (realSpinPolarizationNormalizer_mem_iff n d hd s.val).mpr s.property⟩
    exact (cliffordVacuumCoefficient_spec n (realSpinPolarizationNormalizerHom n d t)).2
  have hcreate (v : Fin n → ℂ) (y : ExteriorAlgebra ℂ (Fin n → ℂ)) :
      F (U : CliffordAlgebra (spinPolarizationForm n)) (ExteriorAlgebra.ι ℂ v * y) =
        ExteriorAlgebra.ι ℂ (X *ᵥ v) * F (U : CliffordAlgebra (spinPolarizationForm n)) y := by
    have h := congrArg (fun a : CliffordAlgebra (spinPolarizationForm n) ↦ a * (U : CliffordAlgebra (spinPolarizationForm n)))
      (realSpinUnitary_creation_conjugation n d s v)
    have he : (U : CliffordAlgebra (spinPolarizationForm n)) *
        CliffordAlgebra.ι (spinPolarizationForm n) (v, 0) =
          CliffordAlgebra.ι (spinPolarizationForm n) (X *ᵥ v, 0) * (U : CliffordAlgebra (spinPolarizationForm n)) := by
      simpa only [U, mul_assoc, Units.inv_mul, mul_one] using h
    have hF := congrArg (fun a : CliffordAlgebra (spinPolarizationForm n) ↦ F a y) he
    simpa only [F, map_mul, Module.End.mul_apply, spinPolarizationCliffordAction_creation,
      LinearMap.mulLeft_apply] using hF
  change F (U : CliffordAlgebra (spinPolarizationForm n)) x = ω • ExteriorAlgebra.map (Matrix.toLin' X) x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hω, map_smul, map_one]
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_comm c ω 1
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add, smul_add]
  | ι_mul v x hx =>
    rw [hcreate, hx, map_mul, ExteriorAlgebra.map_apply_ι]
    rw [mul_smul_comm]
    rfl

end ClassicalFPP.SectionSix

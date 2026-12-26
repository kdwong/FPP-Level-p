import ClassicalFPP.SectionSixCliffordRealDescent

/-! The real structure in the original unitary polarization. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem coordinateCliffordRealStructure_complexification {I : Type*}
    [Fintype I] [DecidableEq I] (w : I → ℝ)
    (x : CliffordAlgebra (QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ)))) :
    coordinateCliffordComplexification w (coordinateCliffordRealStructure w x) =
      (Algebra.TensorProduct.congr Complex.conjAe (AlgEquiv.refl (R := ℝ)))
        (coordinateCliffordComplexification w x) := by
  exact (coordinateCliffordComplexification w).apply_symm_apply _

theorem coordinateCliffordRealStructure_algebraMap {I : Type*}
    [Fintype I] [DecidableEq I] (w : I → ℝ) (z : ℂ) :
    coordinateCliffordRealStructure w (algebraMap ℂ _ z) =
      algebraMap ℂ _ (starRingEnd ℂ z) := by
  apply (coordinateCliffordComplexification w).injective
  rw [coordinateCliffordRealStructure_complexification, AlgEquiv.commutes, AlgEquiv.commutes]
  change (Algebra.TensorProduct.congr Complex.conjAe (AlgEquiv.refl (R := ℝ)))
    (z ⊗ₜ[ℝ] (1 : CliffordAlgebra _)) = (starRingEnd ℂ z) ⊗ₜ[ℝ] 1
  simp

theorem coordinateCliffordRealStructure_smul {I : Type*}
    [Fintype I] [DecidableEq I] (w : I → ℝ) (z : ℂ)
    (x : CliffordAlgebra (QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ)))) :
    coordinateCliffordRealStructure w (z • x) =
      (starRingEnd ℂ z) • coordinateCliffordRealStructure w x := by
  rw [Algebra.smul_def, map_mul, coordinateCliffordRealStructure_algebraMap, Algebra.smul_def]

theorem coordinateCliffordRealStructure_ι {I : Type*}
    [Fintype I] [DecidableEq I] (w : I → ℝ) (v : I → ℂ) :
    coordinateCliffordRealStructure w
      (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))) v) =
      CliffordAlgebra.ι _ (fun i ↦ starRingEnd ℂ (v i)) := by
  let Q := QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))
  have hv : CliffordAlgebra.ι Q v =
      complexifyCoordinateClifford w (CliffordAlgebra.ι _ (fun i ↦ (v i).re)) +
        Complex.I • complexifyCoordinateClifford w (CliffordAlgebra.ι _ (fun i ↦ (v i).im)) := by
    rw [complexifyCoordinateClifford_ι, complexifyCoordinateClifford_ι]
    change CliffordAlgebra.ι Q v = CliffordAlgebra.ι Q (fun i ↦ ((v i).re : ℂ)) +
      Complex.I • CliffordAlgebra.ι Q (fun i ↦ ((v i).im : ℂ))
    rw [← map_smul, ← map_add]
    congr 1
    funext i
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      (Complex.re_add_im (v i)).symm
  rw [hv, map_add, coordinateCliffordRealStructure_smul,
    coordinateCliffordRealStructure_real, coordinateCliffordRealStructure_real,
    complexifyCoordinateClifford_ι, complexifyCoordinateClifford_ι]
  change CliffordAlgebra.ι Q (fun i ↦ ((v i).re : ℂ)) +
    (starRingEnd ℂ Complex.I) • CliffordAlgebra.ι Q (fun i ↦ ((v i).im : ℂ)) = _
  rw [← map_smul, ← map_add]
  congr 1
  funext i
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- The established polarization is an isometry of the full complex
quadratic spaces when the signature coefficients square to one. -/
def complexSpinPolarizationEquiv (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, d i ^ 2 = 1) :
    QuadraticMap.IsometryEquiv
      (QuadraticMap.weightedSumSquares ℂ (fun p : Fin n ⊕ Fin n ↦ ((Sum.elim d d p : ℝ) : ℂ)))
      (spinPolarizationForm n) where
  toLinearEquiv := LinearEquiv.ofBijective (complexSpinPolarization n d)
    (complexSpinPolarization_bijective n d hd)
  map_app' := complexSpinPolarization_quadratic n d

/-- The polarized Clifford algebra as the scalar extension of the
original real signature Clifford algebra. -/
def spinPolarizationComplexification (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, d i ^ 2 = 1) :
    CliffordAlgebra (spinPolarizationForm n) ≃ₐ[ℂ]
      ℂ ⊗[ℝ] CliffordAlgebra (realUnitarySpinForm n d) :=
  (CliffordAlgebra.equivOfIsometry (complexSpinPolarizationEquiv n d hd)).symm.trans
    (coordinateCliffordComplexification (Sum.elim d d))

theorem spinPolarizationComplexification_real (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (x : CliffordAlgebra (realUnitarySpinForm n d)) :
    spinPolarizationComplexification n d hd (realSpinPolarizationClifford n d x) = 1 ⊗ₜ[ℝ] x := by
  let F := CliffordAlgebra.equivOfIsometry (complexSpinPolarizationEquiv n d hd)
  change coordinateCliffordComplexification (Sum.elim d d)
    (F.symm (F (complexifyCoordinateClifford (Sum.elim d d) x))) = _
  rw [AlgEquiv.symm_apply_apply, coordinateCliffordComplexification_real]

theorem realSpinPolarizationClifford_injective (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) : Function.Injective (realSpinPolarizationClifford n d) :=
  (CliffordAlgebra.equivOfIsometry (complexSpinPolarizationEquiv n d hd)).injective.comp
    (complexifyCoordinateClifford_injective (Sum.elim d d))

/-- Scalar conjugation transported to the actual unitary polarization. -/
def spinPolarizationRealStructure (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, d i ^ 2 = 1) :
    CliffordAlgebra (spinPolarizationForm n) ≃ₐ[ℝ] CliffordAlgebra (spinPolarizationForm n) :=
  let F := CliffordAlgebra.equivOfIsometry (complexSpinPolarizationEquiv n d hd)
  (F.symm.restrictScalars ℝ).trans
    ((coordinateCliffordRealStructure (Sum.elim d d)).trans (F.restrictScalars ℝ))

theorem spinPolarizationRealStructure_fixed_iff (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (x : CliffordAlgebra (spinPolarizationForm n)) :
    spinPolarizationRealStructure n d hd x = x ↔
      ∃ a : CliffordAlgebra (realUnitarySpinForm n d), realSpinPolarizationClifford n d a = x := by
  let F := CliffordAlgebra.equivOfIsometry (complexSpinPolarizationEquiv n d hd)
  constructor
  · intro hx
    have hreal : coordinateCliffordRealStructure (Sum.elim d d) (F.symm x) = F.symm x := by
      have h := congrArg F.symm hx
      exact (F.symm_apply_apply _).symm.trans h
    obtain ⟨a, ha⟩ := (coordinateCliffordRealStructure_fixed_iff (Sum.elim d d) (F.symm x)).mp hreal
    refine ⟨a, ?_⟩
    change F (complexifyCoordinateClifford (Sum.elim d d) a) = x
    rw [ha, F.apply_symm_apply]
  · rintro ⟨a, rfl⟩
    change F (coordinateCliffordRealStructure (Sum.elim d d)
      (F.symm (F (complexifyCoordinateClifford (Sum.elim d d) a)))) = _
    rw [F.symm_apply_apply, coordinateCliffordRealStructure_real]
    rfl

theorem spinPolarizationRealStructure_ι (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (v : (Fin n ⊕ Fin n) → ℂ) :
    spinPolarizationRealStructure n d hd
      (CliffordAlgebra.ι (spinPolarizationForm n) (complexSpinPolarization n d v)) =
        CliffordAlgebra.ι (spinPolarizationForm n)
          (complexSpinPolarization n d (fun i ↦ starRingEnd ℂ (v i))) := by
  let F := CliffordAlgebra.equivOfIsometry (complexSpinPolarizationEquiv n d hd)
  have hF (u : (Fin n ⊕ Fin n) → ℂ) :
      F (CliffordAlgebra.ι _ u) =
        CliffordAlgebra.ι (spinPolarizationForm n) (complexSpinPolarization n d u) :=
    CliffordAlgebra.map_apply_ι (complexSpinPolarizationEquiv n d hd).toIsometry u
  rw [← hF v, ← hF (fun i ↦ starRingEnd ℂ (v i))]
  change F (coordinateCliffordRealStructure (Sum.elim d d)
    (F.symm (F (CliffordAlgebra.ι _ v)))) = F (CliffordAlgebra.ι _ (fun i ↦ starRingEnd ℂ (v i)))
  rw [F.symm_apply_apply, coordinateCliffordRealStructure_ι]

end ClassicalFPP.SectionSix

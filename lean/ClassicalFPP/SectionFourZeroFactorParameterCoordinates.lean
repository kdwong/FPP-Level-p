import ClassicalFPP.SectionFourZeroFactorCartan
import ClassicalFPP.SectionFourCoarseFullParameterShift
import ClassicalFPP.SectionFourZeroFactorWeights

/-! Restriction of the common full parameter to the actual zero axes. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private theorem fullWeight_axis {n : ℕ} (ψ : Module.Dual ℂ (originalNativeFullCartan n))
    (H : originalNativeFullCartan n) (i : Fin n)
    (hH : originalNativeFullCartanCoordinates n H = Pi.single i 1) :
    ψ H = (originalNativeFullWeightBasis n).repr ψ i := by
  have he := congrArg (fun η : Module.Dual ℂ (originalNativeFullCartan n) ↦ η H)
    ((originalNativeFullWeightBasis n).sum_repr ψ)
  have he' : (∑ j, (originalNativeFullWeightBasis n).repr ψ j *
      originalNativeFullCartanCoordinates n H j) = ψ H := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      originalNativeFullWeightBasis_eval] using he
  rw [hH] at he'
  simpa [Pi.single_apply] using he'.symm

private theorem zeroFactor_inclusion_axis {n : ℕ} (c : Fin n → ℝ)
    (j : Fin (contentLevelIndexSet c 0).card) :
    originalNativeFullCartanCoordinates n
      (zeroFactorCartanInclusion c ((originalNativeFullCartanCoordinates _).symm (Pi.single j 1))) =
      Pi.single (contentLevelIndex c 0 j) 1 := by
  let e := zeroFirstProductAxes c
  change (originalNativeFullCartanCoordinates n)
    ((originalNativeFullCartanCoordinates n).symm (fun k ↦
      Sum.elim (originalNativeFullCartanCoordinates (contentLevelIndexSet c 0).card
        ((originalNativeFullCartanCoordinates (contentLevelIndexSet c 0).card).symm (Pi.single j 1)))
        (originalNativeFullCartanCoordinates (nonzeroContentIndexSet c).card
          (0 : originalNativeFullCartan (nonzeroContentIndexSet c).card)) (e k))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_zero]
  funext k
  obtain ⟨k, rfl⟩ := e.symm.surjective k
  have hj : contentLevelIndex c 0 j = e.symm (.inl j) := (zeroFirstProductAxes_zero c j).symm
  cases k with
  | inl k =>
      simp only [Equiv.apply_symm_apply, Sum.elim_inl, hj, Pi.single_apply,
        e.symm.injective.eq_iff, Sum.inl.injEq]
  | inr k =>
      simp only [Equiv.apply_symm_apply, Sum.elim_inr, hj, Pi.single_apply,
        e.symm.injective.eq_iff, Sum.inr_ne_inl, if_false, Pi.zero_apply]

/-- Native full-weight coordinates restrict to the same original zero axes. -/
theorem zeroFactorFullParameter_coordinates {n : ℕ} (c : Fin n → ℝ)
    (ψ : Module.Dual ℂ (originalNativeFullCartan n))
    (j : Fin (contentLevelIndexSet c 0).card) :
    (originalNativeFullWeightBasis _).repr (zeroFactorFullParameter c ψ) j =
      (originalNativeFullWeightBasis n).repr ψ (contentLevelIndex c 0 j) := by
  let H := (originalNativeFullCartanCoordinates (contentLevelIndexSet c 0).card).symm (Pi.single j 1)
  calc
    _ = (zeroFactorFullParameter c ψ) H :=
      (fullWeight_axis _ H j (LinearEquiv.apply_symm_apply _ _)).symm
    _ = ψ (zeroFactorCartanInclusion c H) := rfl
    _ = _ := fullWeight_axis ψ _ _ (zeroFactor_inclusion_axis c j)

/-- The actual fine nilradical half-sum vanishes after restriction to the
complete zero-content Cartan. -/
theorem zeroFactorFullParameter_rhoU (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) :
    zeroFactorFullParameter (signedContent μ) (originalContentParabolic n μ hμ hc).rhoU = 0 := by
  apply (originalNativeFullWeightBasis _).repr.injective
  ext j
  rw [zeroFactorFullParameter_coordinates, map_zero, Finsupp.zero_apply,
    originalNativeFullWeightBasis_repr_compact]
  exact originalAdaptedGrading_rhoU_zero_coordinate n μ hμ (signedContent μ) hc
    (originalContentGrading_adapted n μ hμ) _ (contentLevelIndex_level _ _ j)

/-- The common ambient parameter and the fine selected parameter have
identical restrictions to the same residual symplectic factor. -/
theorem zeroFactorFullParameter_add_rhoU (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) (ψ : Module.Dual ℂ (originalNativeFullCartan n)) :
    let ρ : Module.Dual ℂ (originalNativeFullCartan n) := (originalContentParabolic n μ hμ hc).rhoU
    zeroFactorFullParameter (signedContent μ) (ψ + ρ) =
      zeroFactorFullParameter (signedContent μ) ψ := by
  dsimp only
  let ρ : Module.Dual ℂ (originalNativeFullCartan n) := (originalContentParabolic n μ hμ hc).rhoU
  change zeroFactorFullParameter (signedContent μ) (ψ + ρ) = _
  have he : zeroFactorFullParameter (signedContent μ) (ψ + ρ) =
      zeroFactorFullParameter (signedContent μ) ψ +
        zeroFactorFullParameter (signedContent μ) (originalContentParabolic n μ hμ hc).rhoU := by
    ext H
    rfl
  rw [he, zeroFactorFullParameter_rhoU n μ hμ hc, add_zero]

end ClassicalFPP.SectionFour

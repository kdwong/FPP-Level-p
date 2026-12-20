import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompact
import ClassicalFPP.MatrixCompactPeak

/-! Smoothness of the defining orthogonal-plane representation. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

/-- The complexified defining action of the actual orthogonal plane is smooth. -/
theorem planeDiscreteDefining_smooth :
    @IsSmoothFiniteRepresentation
      planeOriginalPlaneCompactModel planeOriginalPlaneCompactModel
      planeOriginalPlaneCompact (Fin 2 → ℂ)
      inferInstance inferInstance inferInstance
      𝓘(ℝ, planeOriginalPlaneCompactModel)
      inferInstance inferInstance planeOriginalPlaneCompactChart
      inferInstance inferInstance inferInstance inferInstance
      inferInstance planeDiscreteDefiningRepresentation := by
  let hmat :=
    Units.contMDiff_val.comp (contMDiff_typeAOrthogonal_subtype (0 : Fin 2))
  let l (a b : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      ((LinearMap.proj b : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).comp
        (LinearMap.proj a : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] (Fin 2 → ℝ))).toContinuousLinearMap
  let hQ (a b : Fin 2) := (l a b).contMDiff.comp hmat
  exact @ClassicalFPP.MatrixNormalization.isSmoothFinite_realMatrixComplexRepresentation
    planeOriginalPlaneCompact planeOriginalPlaneCompactModel
    planeOriginalPlaneCompactModel (Fin 2)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    𝓘(ℝ, planeOriginalPlaneCompactModel)
    planeOriginalPlaneCompactChart planeDiscreteRealMatrix hQ

/-- Every symmetric power of the defining orthogonal-plane representation
is smooth and finite dimensional. -/
theorem exists_planeDiscreteSmoothSymmetricPower (j : ℕ) :
    ∃ R : Representation ℂ planeOriginalPlaneCompact
        (Sym[ℂ]^j (Fin 2 → ℂ)),
      ∃ h : Module.Finite ℂ (Sym[ℂ]^j (Fin 2 → ℂ)),
        @IsSmoothFiniteRepresentation
          planeOriginalPlaneCompactModel planeOriginalPlaneCompactModel
          planeOriginalPlaneCompact (Sym[ℂ]^j (Fin 2 → ℂ))
          inferInstance inferInstance inferInstance
          𝓘(ℝ, planeOriginalPlaneCompactModel)
          inferInstance inferInstance planeOriginalPlaneCompactChart
          inferInstance inferInstance inferInstance inferInstance
          h R ∧
        ∀ g (x : Fin j → (Fin 2 → ℂ)),
          R g (SymmetricPower.tprod ℂ x) =
            SymmetricPower.tprod ℂ
              (planeDiscreteDefiningRepresentation g ∘ x) := by
  obtain ⟨R, hR⟩ := exists_planeDiscreteSymmetricPower j
  letI : ChartedSpace planeOriginalPlaneCompactModel planeOriginalPlaneCompact :=
    planeOriginalPlaneCompactChart
  obtain ⟨h, hs⟩ := isSmoothFiniteRepresentation_symmetricPower
    planeDiscreteDefiningRepresentation j inferInstance
    planeDiscreteDefining_smooth R hR
  exact ⟨R, h, hs, hR⟩

end ClassicalFPP.SectionFour.RealPlane

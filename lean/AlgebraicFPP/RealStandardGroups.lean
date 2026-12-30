import SharedGK.Modules.Basic
import AlgebraicFPP.RealStandardCriterion

/-! The real standard module criterion on the actual maximal compact pairs. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct

namespace ClassicalFPP

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false

namespace ABPTV

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

/-- The preconnected compact group used on an ordinary spin family
provides connectedness and the separating real points. -/
theorem CompactRealization.pairing_of_preconnected_standards (K : CompactRealization A₀)
    [PreconnectedSpace K.K] (hr : P.AdjointDefinedOverReal)
    (hs : RealStandardRealizationStatement (R := R) P) :
    CompactRealFormPairingStatement (R := R) P := by
  letI : ConnectedSpace K.K := ConnectedSpace.mk (toPreconnectedSpace := inferInstance)
    (show Nonempty K.K from ⟨(1 : K.K)⟩)
  exact K.pairing_of_real_standards hr K.connected hs

end ABPTV

namespace ClassicalLinearRealGroup
open ABPTV

variable {A K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing K] [HopfAlgebra ℝ K]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ A)] {G : ClassicalLinearRealGroup A}

local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ A

/-- On the maximal compact subgroup of the classical real group the
ordinary realization hypothesis suffices for the compact real form. -/
theorem HasCompactPair.pairing_of_real_standards :
    letI := G.simple
    ∀ {P : CartanPair K 𝔤₀}, G.HasCompactPair P →
      letI := P.complex_isKilling
      ∀ [R : P.pairCoordinates.Presentation], RealStandardRealizationStatement (R := R) P →
        CompactRealFormPairingStatement (R := R) P := by
  letI := G.simple
  intro P h
  letI := P.complex_isKilling
  intro R hs
  letI := HasCompactPair.finite_type (G := G) h
  obtain ⟨C, _, _, hc⟩ := HasCompactPair.realization (G := G) h
  exact C.pairing_of_real_standards (HasCompactPair.adjoint_real (G := G) h) hc hs

/-- Theorem 2.4 for the indicated classical pair under the real
standard module realization and generic exchange hypotheses. -/
theorem HasCompactPair.hermitianCriterion_of_real_standards :
    letI := G.simple
    ∀ {P : CartanPair K 𝔤₀}, G.HasCompactPair P →
      letI := P.complex_isKilling
      ∀ [R : P.pairCoordinates.Presentation], RealStandardRealizationStatement (R := R) P →
        HermitianCriterionStatement.{0,0,0} (R := R) P := by
  letI := G.simple
  intro P h
  letI := P.complex_isKilling
  intro R hs
  exact HasCompactPair.hermitianCriterion (G := G) h
    (HasCompactPair.pairing_of_real_standards (G := G) h hs)

end ClassicalLinearRealGroup
end ClassicalFPP

import AlgebraicFPP.CartanTwistCriterion
import AlgebraicFPP.CartanTwistInner
import AlgebraicFPP.CompactSubgroup
import ClassicalFPP.CartanHermitianCore
import ClassicalFPP.CompactBottomCartan

/-! Theorem 2.4 on an algebraic maximal compact pair. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4000

namespace ABPTV

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

/-- The real compact points separate regular functions because the
given compact realization already does. -/
theorem CompactRealization.real_separating (K : CompactRealization A₀) :
    SeparatingPointFamily (fun k : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ k) :=
  fun a b h ↦ K.separating a b (fun k ↦ h (K.point k).ofConv)

/-- The form criterion on the original algebraic pair. The only input
concerning real infinitesimal characters is existence of the pairing
invariant for the compact real form. -/
theorem CompactRealization.hermitianCriterion (K : CompactRealization A₀)
    (hr : P.AdjointDefinedOverReal)
    (h : CompactRealFormPairingStatement (R := R) P) :
    HermitianCriterionStatement.{0,0,0} (R := R) P :=
  hermitianCriterion_of_compactRealForm (P := P) (R := R) hr K.real_separating h

/-- For the application to the inducing series in Section 7 the Cartan
data of Theorem 2.3 imply reality of the adjoint action. -/
theorem CompactRealization.hermitianCriterion_of_bottomLayer (K : CompactRealization A₀)
    {B : Type} [CommRing B] [HopfAlgebra ℂ B] {D : CompactWeightData P}
    {Q : ProperThetaStableParabolic P B} (C : BottomLayerCartan D Q)
    (h : CompactRealFormPairingStatement (R := R) P) :
    HermitianCriterionStatement.{0,0,0} (R := R) P :=
  K.hermitianCriterion C.realAdjoint h

end ABPTV

namespace ClassicalLinearRealGroup

open ABPTV
variable {A K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing K] [HopfAlgebra ℝ K]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ A)] {G : ClassicalLinearRealGroup A}

local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ A

/-- For the actual compact pair of a classical group, both the reality of
the adjoint action and the separation by real compact points follow from
the given subgroup. The result applies to every presentation of this pair. -/
theorem HasCompactPair.hermitianCriterion :
    letI := G.simple
    ∀ {P : CartanPair K 𝔤₀}, G.HasCompactPair P →
      letI := P.complex_isKilling
      ∀ [R : P.pairCoordinates.Presentation], CompactRealFormPairingStatement (R := R) P →
        HermitianCriterionStatement.{0,0,0} P := by
  let := G.simple
  intro P h
  let := P.complex_isKilling
  intro R hp
  have hr := HasCompactPair.adjoint_real (G := G) h
  obtain ⟨_, hx, _⟩ := h
  exact hermitianCriterion_of_compactRealForm (P := P) (R := R) hr hx.separating hp

/-- In the inner case the compact element implements the required Cartan
twist. Connectedness follows from maximal compactness in the stated group. -/
theorem HasCompactPair.hermitian_of_inner :
    letI := G.simple
    ∀ {P : CartanPair K 𝔤₀}, G.HasCompactPair P →
      letI := P.complex_isKilling
      ∀ [R : P.pairCoordinates.Presentation] (k : R.K),
        (∀ z, R.pair.adjoint k z = complexificationLieEquiv P.theta z) →
        CompactRealFormPairingStatement P →
        ∀ (X : HC.{0} R.pair) (C : PositiveCartan (ℂ ⊗[ℝ] 𝔤₀)), Simple X →
          C.HasRealInfinitesimalCharacter X.obj.lieAction → IsHermitian (P := P) R X := by
  let := G.simple
  intro P h
  let := P.complex_isKilling
  intro R k hk hp X C hs hχ
  let := HasCompactPair.finite_type (G := G) h
  obtain ⟨_, _, _, hc⟩ := HasCompactPair.realization (G := G) h
  exact hermitian_of_inner_cartan (P := P) (R := R) X
    (HasCompactPair.hermitianCriterion (G := G) h hp) k hk hc C hs hχ

end ClassicalLinearRealGroup
end ClassicalFPP

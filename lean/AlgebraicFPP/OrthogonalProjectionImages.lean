import AlgebraicFPP.OrthogonalProjectionSeries
import AlgebraicFPP.SpinProjectionImages

/-! Projected ordinary images in the two possible compact weight lattices. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 990000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven SectionFour CompactFactor

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))

variable (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (R : SpinTorus D (Basis.ofEquivFun (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)))
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K]

/-- The spin alternative only asks for ordinary images with the inducing
character and the compact types determined by the projected parameter. -/
def HasProjectionImages [ρP : P.pairCoordinates.Presentation] : Prop :=
  ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    (C : BottomLayerCartan D Q) (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (H : ABPTV.InvariantHermitianForm ρP X) (Λ : Q.C.DominantRealParameter),
    (ABPTV.inCoordinates ρP X).IsIrreducible → H.Nondegenerate →
    D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ →
    HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter →
    (¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) → Λ.OutsideFPP →
    ∀ (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
      (hα : Antitone α) (hβ : Antitone β),
      (D.IsHighestWeight μ (integralRows (s.basis (basis₀)) α β) →
        C.Dominant (fun _ ↦ True) (integralRows (s.basis (basis₀)) α β + (2 : ℂ) • D.rho) →
        IntegralProjectionSigns P hθ D Q C hD s hα hβ X μ Λ) ∧
      (R.Genuine X → D.IsHighestWeight μ (spinRows (s.basis (basis₀)) α β) →
        C.Dominant (fun _ ↦ True) (spinRows (s.basis (basis₀)) α β + (2 : ℂ) • D.rho) →
        SpinProjectionImages P hθ D Q C hD K s α β X μ Λ)

include order hδ hpos in
theorem projection_series_of_images [ρP : P.pairCoordinates.Presentation]
    (hp : HasSignatureAction P) (hN : D.HasKillingNorm)
    (images : HasProjectionImages (ρP := ρP) P hθ D hD R K) :
    HasProjectionSeries (ρP := ρP) P hθ D hD R := by
  intro B _ _ Q _ C X μ H Λ hi hH hl hχ hno hout s α β hα hβ
  obtain ⟨h₁,h₂⟩ := images Q C X μ H Λ hi hH hl hχ hno hout s hα hβ
  refine ⟨h₁,fun hg hμ hd ↦ ?_⟩
  exact projection_signs_of_images P hθ D Q C hD K hpos s hp hN R
    (order.trans hδ) hδ hα hβ ((ABPTV.inCoordinates_simple ρP X).mpr hi)
    hl.1 hμ Λ hχ (h₂ hg hμ hd)

end ClassicalFPP.SectionSix

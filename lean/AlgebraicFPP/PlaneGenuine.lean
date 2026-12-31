import SharedGK.Modules.Basic
import AlgebraicFPP.SpinImagesAfterDescent
import AlgebraicFPP.PlaneProjectionImages

/-! The restricted genuine assertion from ordinary induction and its normalized operators. -/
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

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (R : SpinTorus D (Basis.ofEquivFun (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)))



variable (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K]

/-- For strictly positive mixed contents only the original inducing data and
operators are required at a parameter in the exceptional alternative. -/
def HasGenuineOrdinaryInputs [ρP : P.pairCoordinates.Presentation] : Prop :=
  ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    (C : BottomLayerCartan D Q) (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (H : ABPTV.InvariantHermitianForm ρP X) (Λ : Q.C.DominantRealParameter),
    (ABPTV.inCoordinates ρP X).IsIrreducible → H.Nondegenerate →
    D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ →
    HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter →
    (¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) → Λ.OutsideFPP →
    ∀ (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
      (_hα : Antitone α) (_hβ : Antitone β),
      R.Genuine X → D.IsHighestWeight μ (spinRows (s.basis (basis₀)) α β) →
        C.Dominant (fun _ ↦ True) (spinRows (s.basis (basis₀)) α β + (2 : ℂ) • D.rho) →
        SpinOrdinaryInputs P hθ D Q C hD K s α β X μ Λ

include hpos in
theorem genuine_projection_images_of_ordinary
    [ρP : P.pairCoordinates.Presentation] (hp : HasSignatureAction P) (hn : D.HasKillingNorm)
    (src : HasGenuineOrdinaryInputs (ρP := ρP) P hθ D hD R K) :
    HasGenuineProjectionImages (ρP := ρP) P hθ D hD R K := by
  intro B _ _ Q _ C X μ H Λ hX hH hl hχ hno hout s α β ha hb hg hμ hd
  exact spin_projection_of_ordinary P hθ D Q C hD K s hpos hp hn R
    ((ABPTV.simple_iff_irreducible ρP X).mpr hX) hl.1 hμ Λ hχ
    (src Q C X μ H Λ hX hH hl hχ hno hout s ha hb hg hμ hd)

#print axioms genuine_projection_images_of_ordinary
end ClassicalFPP.SectionSix

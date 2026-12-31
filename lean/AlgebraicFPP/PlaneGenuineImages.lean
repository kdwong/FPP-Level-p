import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneNonzeroProjection
import AlgebraicFPP.SpinImagesAfterDescent
import AlgebraicFPP.OrthogonalProjectionImages
import AlgebraicFPP.SpinQuotient

/-! Reduction of the genuine assertion to the two cases with zero contents. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 990000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
  (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
local notation "r" => ABPTV.ambientPresentation P ha


variable (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K]

/-- The principal series statement when at least one content vanishes. -/
def HasGenuineLineImages [ρP : P.pairCoordinates.Presentation] : Prop :=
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
        (∃ i, SectionSeven.contents α β ε δ i = 0) → SpinProjectionImages P hθ D Q C hD K s α β X μ Λ


include hpos in
theorem genuine_images_of_lines [ρP : P.pairCoordinates.Presentation]
    (hp : HasSignatureAction P) (hn : D.HasKillingNorm)
    (ne : Nonempty (Fin a ⊕ Fin b)) (laws : PlaneInductionTheorems)
    (line : HasGenuineLineImages P hθ D hD R K) :
    HasGenuineProjectionImages P hθ D hD R K := by
  intro B _ _ Q _ C X μ H Λ hX hH ho hχ hng hout s α β hα hβ hg hμ hd
  by_cases hz : ∃ i, SectionSeven.contents α β ε δ i = 0
  · exact line Q C X μ H Λ hX hH ho hχ hng hout s hα hβ hg hμ hd hz
  · have ha : ¬ ∀ i, SectionSeven.contents α β ε δ i = 0 :=
      fun h ↦ hz ⟨.inl (Classical.choice ne),h _⟩
    exact spin_projection_without_zero P hθ D Q C hD K s hpos hp hn R
      ((ABPTV.inCoordinates_simple ρP X).mpr hX) ho.1 hμ Λ hχ ha hz laws

#print axioms genuine_images_of_lines
end ClassicalFPP.SectionSix

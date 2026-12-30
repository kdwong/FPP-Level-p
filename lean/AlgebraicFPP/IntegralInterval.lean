import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.IntervalProjection
import AlgebraicFPP.UnitaryProjection
import AlgebraicFPP.OrientedBottom

/-! Passage from the two compact projections of the interval
Levi to the positive chain in the lowest-type correspondence. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 530000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP
open SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

open SectionThree SectionFour SectionFive

variable {α : SectionSix.Weight a} {β : SectionSix.Weight b} {v : FullIndex a b ε δ → ℝ}
  {A₂ g₂ : Type} [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g₂] [LieAlgebra ℂ g₂]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂} {W : Representations.{0} P₂}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (I : ABPTV.BottomLayerInput C X) (hμ : I.lowestType = μ) (h23 : ABPTV.Theorem23Statement P)
  (real₂ : CompactRealization γ₂) (irr : W.IsIrreducible)
  (hα : Antitone α) (hβ : Antitone β)

include hμ real₂ irr hα hβ in
omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem SectionSix.PositiveChain.located_interval (T : PositiveChain α β ε δ v)
    (hη : I.weight = integralRows (e₀) α β) (real₁ : CompactRealization T.F.conjugation)
    (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
      T.F.conjugation γ₂ (I.selectedLevi h23).inducing (T.F.representation T.d) W)
    (U : PositiveInterval α β ε δ 0 T.rows.top T.rows.bottom)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = Sum.elim U.x U.y i)
    (hL : PlaneFactors (A₁ := T.A) (A₂ := A₂) C L.compactLift (e₀) T.rows.top T.rows.bottom)
    (hw : ∀ {σ : CompactType A₂} {ξ} (S : ExteriorCartan C L.compact.coordinates σ ξ),
      (∀ Y, S.lift Y = L.compactLift Y) →
        S.UnitaryWeights T.F (e₀) T.rows.top T.rows.bottom
          (planeDeterminant (e₀) T.rows.top T.rows.bottom (U.character T.rows.shift))) :
    T.Located (e₀) X μ h23 := by
  refine SectionSix.PositiveChain.located_of_product_projection (h23 := h23) I hμ real₂ irr _ T hη real₁ L ?_ hw
  refine selected_interval_projection P hθ D Q C hD s I h23 U hα hβ T.rows.top_site
    T.rows.bottom_site ?_ ?_ hg hL
  · intro i
    simp only [hη,integralRows, signedRows, realCoordinateWeightMap_coefficients,
      Sum.elim_inl, Int.cast_natCast, add_zero]
  intro i
  simp only [hη,integralRows, signedRows, realCoordinateWeightMap_coefficients,
    Sum.elim_inr, Int.cast_natCast, add_zero]

end ClassicalFPP

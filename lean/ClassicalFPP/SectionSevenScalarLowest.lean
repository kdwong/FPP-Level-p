import AlgebraicFPP.HCForms
import ClassicalFPP.SectionSevenGenuineRows
import ClassicalFPP.SectionSixOriginalInvariantGram
import ClassicalFPP.SectionSixOriginalCompactSites
import ClassicalFPP.SectionSevenRowCost

/-! Minimality of the spin and half-spin types in the norm of a
lowest compact type. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "e₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "wt" => signatureChosenCompactWeight (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "T₀" => signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "J" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "color" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)

include C in
theorem scalar_spin_lowest (hε : ε ≤ 1) (hδ : δ ≤ 1) (hpos : D.positiveElement = T₀)
    (R : SpinTorus D (Basis.ofEquivFun (coords))) (hg : R.Genuine X)
    (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction) {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ)
    (hs : ∀ i, |((e₀).repr χ i).re| = 1/2) {c : ℝ} (hc : 0 < c)
    (hform : ∀ i j, D.weightForm (e₀ i) (e₀ j) = if i = j then c else 0) :
    D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ := by
  refine ⟨ho,χ,hχ,fun ν ψ ho' hψ ↦ ?_⟩
  exact GenuineRows.cost_le (e₀)
    (signed_genuine_rows P hθ D hD C hε hδ hpos R hg ho hχ)
    (signed_genuine_rows P hθ D hD C hε hδ hpos R hg ho' hψ) hs
    (signature_original_shifted_weight_coordinates P D hθ hD hpos hε hδ) hc hform

end ClassicalFPP.SectionSeven

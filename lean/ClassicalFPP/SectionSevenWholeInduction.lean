import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSevenGenuineRows
import ClassicalFPP.SectionSevenPrincipalSeries

/-! The ordinary whole-group principal series yields the minimal
transfer. No identification of the detecting constituent with an
ambient isotypic subspace is needed as a hypothesis. -/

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

variable {a b ε δ : ℕ}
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
  {α : Weight a} {β : Weight b} {v : FullIndex a b ε δ → ℝ}

include C in
theorem signature_shifted_chamber (hpos : D.positiveElement = T₀)
    (ν : CompactType A₀) (w : Fin a → ℤ) (z : Fin b → ℤ)
    (hν : D.IsHighestWeight ν (shiftedRows (e₀) w z)) :
    RowChamber ε (spinCoordinate w) ∧ RowChamber δ (spinCoordinate z) := by
  have h := signature_row_bounds P hθ D hD C hpos hν
  simpa only [RowChamber,spinCoordinate,shiftedRows,realCoordinateWeightMap_coefficients,
    Sum.elim_inl,Sum.elim_inr,Complex.ofReal_re] using h

include C in
theorem whole_minimal_induction (h23 : ABPTV.Theorem23Statement P)
    (he : ε ≤ 1) (hd : δ ≤ 1) (hpos : D.positiveElement = T₀)
    (ha : Antitone α) (hb : Antitone β) (hz : ∀ i, contents α β ε δ i = 0)
    (L : WholeSeries (e₀) X μ α β ε δ v) :
    MinimalInduction (e₀) X μ h23 α β ε δ v := by
  exact L.minimal C h23 he hd ha hb hz (signature_shifted_chamber P hθ D hD C hpos)

end ClassicalFPP.SectionSeven

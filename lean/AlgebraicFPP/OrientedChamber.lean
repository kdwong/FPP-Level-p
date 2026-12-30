import AlgebraicFPP.HCForms
import AlgebraicFPP.OrthogonalPlaneSigns
import ClassicalFPP.SectionSevenWholeInduction

/-! The chamber of each occurring spin weight after the orientation
of the lowest weight has been fixed. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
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

variable (s : PlaneSigns a b ε δ)
local notation "e₁" => s.basis (e₀)
include C in
theorem oriented_shifted_chamber (hpos : D.positiveElement = T₀)
    (ν : CompactType A₀) (w : Fin a → ℤ) (z : Fin b → ℤ)
    (hν : D.IsHighestWeight ν (shiftedRows (e₁) w z)) :
    RowChamber ε (spinCoordinate w) ∧ RowChamber δ (spinCoordinate z) := by
  let χ := shiftedRows (e₁) w z
  have h := signature_row_bounds P hθ D hD C hpos hν
  have hi := s.top.row_bounds (fun i ↦ (e₀).repr χ (.inl i)) h.1.1 h.1.2
  have hj := s.bottom.row_bounds (fun j ↦ (e₀).repr χ (.inr j)) h.2.1 h.2.2
  have h' :
      ((∀ i j : Fin a, i < j → |((e₁).repr χ (.inl j)).re| ≤ ((e₁).repr χ (.inl i)).re) ∧
        (ε = 1 → ∀ i, 0 ≤ ((e₁).repr χ (.inl i)).re)) ∧
      ((∀ i j : Fin b, i < j → |((e₁).repr χ (.inr j)).re| ≤ ((e₁).repr χ (.inr i)).re) ∧
        (δ = 1 → ∀ i, 0 ≤ ((e₁).repr χ (.inr i)).re)) := by
    simp only [s.repr]
    exact ⟨hi,hj⟩
  simpa only [χ,RowChamber,spinCoordinate,shiftedRows,realCoordinateWeightMap_coefficients,
    Sum.elim_inl,Sum.elim_inr,Complex.ofReal_re] using h'

end ClassicalFPP.SectionSeven

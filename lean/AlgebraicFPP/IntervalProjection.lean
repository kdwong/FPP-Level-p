import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.PositiveInterval
import AlgebraicFPP.IntervalHighest
import AlgebraicFPP.IntervalShift
import ClassicalFPP.BottomLayerApplications

/-! The first projection of the actual lowest weight supplied by
the lowest-type correspondence on a positive interval. -/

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

namespace ClassicalFPP.SectionSix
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

open SectionFour (unitaryTopSite unitaryBottomSite)
variable {p q : ℕ} {α : Weight a} {β : Weight b}
  {l : Fin p ↪o Fin a} {r : Fin q ↪o Fin b}
  {A₁ A₂ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  {X : HC.{0} ρP.pair}
  {w : UnitaryWeight p q} {u t : ℝ}

local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))

omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem selected_interval_projection
    (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
    (U : PositiveInterval α β ε δ t l r)
    (hα : Antitone α) (hβ : Antitone β)
    (ht : ∀ i, (site α ε (l i) : ℝ) = unitaryTopSite w i + u)
    (hb : ∀ j, (site β δ (r j) : ℝ) = unitaryBottomSite w j + u)
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (hg : ∀ i, ((e₀) i C.compactGrading).re = Sum.elim U.x U.y i)
    {L : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀} (F : PlaneFactors (A₁ := A₁) (A₂ := A₂) C L (e₀) l r) :
    FirstProjection (A₁ := A₁) (A₂ := A₂) C L (I.selectedLevi h23).lowestWeight
      (orthogonalUnitaryWeight (e₀) l r w + planeDeterminant (e₀) l r (U.character u)) := by
  have ht₁ := U.first hα hβ
  have ht₂ := U.second hα hβ
  exact F.lowest ht₁ ht₂ ht hb t I.weight _ h₁ h₂ (I.selectedLevi h23).weight_shift
    (intervalShift_top P hθ D Q C hD s ht₁ ht₂ U.y_nonneg hg)
    (intervalShift_bottom P hθ D Q C hD s ht₁ ht₂ U.x_nonneg hg)

end ClassicalFPP.SectionSix

import AlgebraicFPP.Symplectic.Form
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSevenAmbient
import ClassicalFPP.SectionSevenVectorRule
import ClassicalFPP.SectionSevenBottom

/-! The exposed odd row under Hypothesis 2.2, in the signature
Cartan of the original Harish--Chandra module. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 2100000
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
  {X : HC.{0} ρP.pair}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  {α : Weight a} {β : Weight b} {lam : Dual ℂ D.h}

variable {h23 : ABPTV.Theorem23Statement P} {μ : CompactType A₀}

include C in
/-- Proposition 7.2 on the selected signed parameter. -/
theorem proposition72_signature [Nonempty (FullIndex a b ε δ)]
    (order : ε ≤ δ) (hd : δ ≤ 1) (hpos : D.positiveElement = T₀)
    (hα : Antitone α) (hβ : Antitone β)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β)) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    {v : FullIndex a b ε δ → ℝ}
    (hz : (lines ((ε + δ) % 2) (contents α β ε δ) v).SplitZero)
    (out : IntegralDatum.Violation ((ε + δ) % 2) v)
    (good : ¬ IntegralDatum.Separated (contents α β ε δ) v)
    (chains : PositiveFactors (e₀) X μ h23 α β ε δ v)
    (minimal : MinimalInduction (e₀) X μ h23 α β ε δ v)
    (hp : H.PositiveOnFirstNoncompactLevel D) :
    ε = 0 ∧ δ = 1 ∧ Cut α β ∧ ∃ h, Exceptional (contents α β ε δ) v h := by
  have hr : RealRows (e₀) := signature_real_rows P hθ D hD
  have rule := standardSpinVectorRule P hθ D hD (order.trans hd) hd hpos
    C.ambientPoints C.ambientConnected
  exact proposition72 hr rule hα hβ hμ hlow H hH order hd hz out good chains minimal
    (positive_excludes_indefinite H hp)

end ClassicalFPP.SectionSeven

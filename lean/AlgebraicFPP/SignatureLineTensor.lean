import SharedGK.Modules.Basic
import AlgebraicFPP.SpinLineTensor
import AlgebraicFPP.SignatureDefiningRows
import ClassicalFPP.SectionSevenPairCoroot

/-! The tensor in Lemma 7.1 on the given real compact group. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
variable {μ : CompactType A₀} {α : Weight a} {β : Weight b}

theorem signature_line_tensor (s : PlaneSigns a b ε δ)
    (hp : HasSignatureAction P) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ f : ℂ ⊗[ℝ] A₀, f * f = f → f = 0 ∨ f = 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : D.IsHighestWeight μ (spinRows (s.basis (basis₀)) α β))
    (ha : Antitone α) (hb : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hz : 0 < (zeroSet (contents α β ε δ)).card) :
    ∃ allowed, LineTensor (s.basis (basis₀)) α β ε δ allowed := by
  obtain ⟨c,hc⟩ := top_defining_row P hθ D hD s hp hA hconn
  obtain ⟨d,hd⟩ := bottom_defining_row P hθ D hD s hp hA hconn
  refine exists_line_tensor hA hconn hμ ha hb ?_ hc hd hε hδ hz
  intro γ hγ
  rw [hpos] at hγ
  exact s.coroot (basis₀) _ (signature_positive_coroot P hθ D hD hε hδ γ hγ)

end ClassicalFPP.SectionSix

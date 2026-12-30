import AlgebraicFPP.SignatureSpinSymmetry
import AlgebraicFPP.SpinOrdinaryPrincipal

/-! The ordinary-series input to the whole-group case of Lemma 7.1. -/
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
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
variable {μ : CompactType A₀} {α : Weight a} {β : Weight b}


/-- For a prescribed spin lowest type, the Cartan symmetry and the
choice of the row carrying the defining factor follow from the signed
coordinates. The ordinary hypotheses concern only the inducing line,
the selected modules and the action of the standard intertwining operators. -/
theorem signature_whole_series [ρP : P.pairCoordinates.Presentation]
    (X : HC.{0} ρP.pair) (s : PlaneSigns a b ε δ) (v : FullIndex a b ε δ → ℝ)
    (R : SpinTorus D (Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)))
    (hp : HasSignatureAction P) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hc : ∀ f : ℂ ⊗[ℝ] A₀, f * f = f → f = 0 ∨ f = 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : D.IsHighestWeight μ (spinRows (s.basis (basis₀)) α β))
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (source : let L := SectionSeven.lines ((ε + δ) % 2) (contents α β ε δ) v
              ∀ I, LineMotion L.d L.x I → ∀ allowed,
                LineTensor (s.basis (basis₀)) α β ε δ allowed →
                OrdinaryLineData (P := P) X μ ε δ L.d L.x I allowed) :
    WholeSeries (s.basis (basis₀)) X μ α β ε δ v := by
  dsimp only [WholeSeries]
  intro I hm
  have hn : 0 < (zeroSet (contents α β ε δ)).card := by
    obtain ⟨i,_⟩ := hm.nonempty
    exact Nat.zero_lt_of_lt i.isLt
  obtain ⟨allowed,T⟩ := signature_line_tensor P hθ D hD s hp hA hc hpos hμ ha hb he hd hn
  have hs := signature_spin_symmetry P hθ D hD R hA hc ha hb he hd
    (Q := ε = 1 ∧ δ = 1) (fun h k ↦ ⟨h,k⟩)
  exact OrdinaryLineData.principal (source I hm allowed T)
    (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))) hm.nonempty hs T

end ClassicalFPP.SectionSix

import AlgebraicFPP.OrthogonalEvenInner
import AlgebraicFPP.SignatureLineTensor

/-! Innerness of the Cartan involution except in the odd split case of Lemma 7.1. -/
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


theorem signature_spin_symmetry [P.pairCoordinates.Presentation]
    (R : SpinTorus D (Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)))
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hc : ∀ f : ℂ ⊗[ℝ] A₀, f * f = f → f = 0 ∨ f = 1)
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    {Q : Prop} (hq : ε = 1 → δ = 1 → Q) :
    Inner P ∨ ((ε + δ) % 2 = 0 ∧ (zeroSet (contents α β ε δ)).card % 2 = 1 ∧ Q) := by
  by_cases h : ε = 0 ∨ δ = 0
  · left
    refine inner_of_spin_torus (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD R hA hc ?_
    rcases h with h | h
    · exact Or.inl (h.symm ▸ (inferInstance : IsEmpty (Fin 0)))
    exact Or.inr (h.symm ▸ (inferInstance : IsEmpty (Fin 0)))
  have hε : ε = 1 := by omega
  have hδ : δ = 1 := by omega
  have hz := (zero_dimensions ha hb he hd).1
  refine Or.inr ⟨by omega, ?_, hq hε hδ⟩
  rw [← hz]
  omega

end ClassicalFPP.SectionSix

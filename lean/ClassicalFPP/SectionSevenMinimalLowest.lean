import AlgebraicFPP.HCForms
import ClassicalFPP.SectionSevenSplitLowest
import ClassicalFPP.SectionSevenScalarLowest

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
/-- The spin types minimize the shifted compact norm. The
hypothesis in dimension four selects the noncompact split form
when both signatures are even. It is automatic for the residual
groups of Lemma 7.1. -/
theorem minimal_spin_lowest (hε : ε ≤ 1) (hδ : δ ≤ 1) (hpos : D.positiveElement = T₀)
    (h₂ : ε = 0 → δ = 0 → a + b = 2 → a = 1 ∧ b = 1)
    (R : SpinTorus D (Basis.ofEquivFun (coords))) (hg : R.Genuine X)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ)
    (hs : ∀ i, |((e₀).repr χ i).re| = 1/2) : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ := by
  rcases signature_compact_weightForm_gram_classification P hθ D Q C hD hε hδ with
    ⟨he,hd,hn⟩ | ⟨c,hc,hform⟩
  · obtain ⟨ha,hb⟩ := h₂ he hd hn
    subst a b ε δ
    exact split_spin_lowest P hθ D hD C hpos R hg hX ho hχ hs
  exact scalar_spin_lowest P hθ D hD C hε hδ hpos R hg ho hχ hs hc hform

end ClassicalFPP.SectionSeven

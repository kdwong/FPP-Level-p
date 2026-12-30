import AlgebraicFPP.SpinExchangeEvaluation
import AlgebraicFPP.SpinVariationWalls
import ClassicalFPP.LanglandsImageMultiplicity
import ClassicalFPP.SectionThreeAlgebraicForwardCocycle

/-! The adjacent normalizations required on a regular split spin line. -/

noncomputable section
open LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionFour SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]

open CategoryTheory Representation SectionSix Axes Langlands.LinearAlgebraicGroups
set_option quotPrecheck false

open private compactEquivOfPairIso from ClassicalFPP.SectionThreeAlgebraicForwardCocycle

namespace OrdinaryVariation
variable {c d : ℕ}
    (V : Grade c → OrdinaryVariation P E)
    (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))

local notation "M" => (fun (t : Ray) (a : Grade c) ↦ (V a).member t)
local notation "Ix" => Fin c ⊕ Fin c
local notation "ax" => (Sum.elim id id : Ix → Fin c)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Pl" m:max => {ij : Fin m × Fin m // ij.1 ≠ ij.2}

/-- Only the least weights of each circle occur in the normalization.
In even split rank the formal change of sign across the missing short
root has a regular inverse. -/
def OnLowestCircles {e : Ray → Fin c → ℝ}
    (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t a b, Forward (e t) a b → B.regular t a b) : Prop :=
  ∀ t a b (h : Forward (e t) a b), Adjacent a b → ∀ i j, Crosses a b i j →
    let T := B.operator t a b (reg t a b h)
    (ax i ≠ ax j → ∃ (p : Pl (c+d)) (q : Pl c),
      NormalizedExchange (P := P) (exchangeAngularElement U P p q)
        (w (e t) j - w (e t) i) ((V a).evaluate t) ((V b).evaluate t) T) ∧
    (ax i = ax j → 0 < d → ∃ p : Pl (c+d), ∀ z, HalfAngular z →
      ∃ l : E ≃ₗ[ℂ] E, ∀ v, (M t a).action (Complex.I • P.inclusion (U (.inl p))) v = z • v →
        l ((V b).evaluate t (Representations.linearMap T v)) = (V a).evaluate t v) ∧
    (ax i = ax j → d = 0 → B.regular t b a)

theorem values_of_lowest_circles (K : ABPTV.CompactRealization A) (τ : CompactType A)
    {e : Ray → Fin c → ℝ} (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t a b, Forward (e t) a b → B.regular t a b)
    (hl : OnLowestCircles V U (e := e) B reg) :
    ValuesInChambers V K U τ (e := e) B reg := by
  intro t a b h ha i j hij
  obtain ⟨hl₁,hl₂,hl₃⟩ := hl t a b h ha i j hij
  refine ⟨fun hax ↦ ?_,fun hax hd ↦ ?_,fun hax hd ↦ ?_⟩
  · obtain ⟨p,q,hpq⟩ := hl₁ hax
    refine ⟨p,q,fun n hn ↦ ?_⟩
    obtain ⟨l,hk⟩ := hpq.weights (sub_nonneg.mpr (h i j hij)) n hn
    refine ⟨l,fun v _ hv m ↦ ?_⟩
    rw [← Complex.ofReal_sub]
    exact hk (m v) (exchange_angular_weight K τ U p q m hv)
  · obtain ⟨p,hp⟩ := hl₂ hax hd
    refine ⟨p,fun z hz ↦ ?_⟩
    obtain ⟨l,hk⟩ := hp z hz
    exact ⟨l,fun v hv m ↦ hk (m v) (short_angular_weight K τ U p m hv)⟩
  · let f := B.exchangeIso t a b (reg t a b h) (hl₃ hax hd)
    exact (multiplicityPostEquiv (typeAt K.complexPoints τ)
      (compactEquivOfPairIso K.complexPoints f)).bijective

end OrdinaryVariation
end ClassicalFPP.SectionSeven

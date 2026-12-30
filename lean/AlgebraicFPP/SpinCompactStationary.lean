import AlgebraicFPP.SpinTransitionOrigin
import AlgebraicFPP.SpinFixedMellin
import AlgebraicFPP.SpinOrderedImage

/-! The compact parameter dependence of Knapp–Stein operators implies
constancy on each sector of the signed order where all crossed roots are stationary. -/

noncomputable section
open CategoryTheory Representation Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2300

namespace ClassicalFPP.SectionSeven.SignedOrder
open ClassicalFPP.SectionFour

variable {c : ℕ}
variable {A g F K : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [Group K] [AddCommGroup F] [Module ℂ F]
  {P : GKCoordinates A g} [P.Presentation]
  {κ : K →* WithConv (A →ₐ[ℂ] ℂ)} {δ : Representation ℂ K F}
  {S : Ray → Grade c → Representations.{0} P}
variable {E : Type} [AddCommGroup E] [Module ℂ E]
  {ev : ∀ t a, (S t a).V →ₗ[ℂ] E}

namespace CompactIdentifications
open Representations

variable (R : CompactIdentifications ev)
  (hfin : ∀ a, FiniteDimensional ℂ
    (δ.IntertwiningMap ((pointRepresentation (S origin a).coaction).comp κ)))

local notation "D" => R.coordinates (κ := κ) (δ := δ) hfin
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable {x : Fin c → ℝ} {I : Finset (Fin c)}
  (B : AlgebraicKnappSteinFamily S)
  (reg : ∀ t a b, Forward (line x I t) a b → B.regular t a b)

theorem constant_crossings
    (h : B.CompactInvariantOfCrossedParameters (fun a ↦ w a.val)
      (fun t ↦ w (line x I t)) ev) :
    ConstantCrossings ((D).operators (e := line x I) B reg) := by
  intro a b f fixed
  let u := B.operator origin a b (reg origin a b (f origin))
  refine ⟨CrossedIntegral.of_constant _ _ _ _ _ (compactMultiplicityMap κ δ u) ?_⟩
  intro t
  refine R.transition_origin hfin t a b (B.operator t a b (reg t a b (f t))) u ?_
  exact h t origin a b (reg t a b (f t)) (reg origin a b (f origin))
    (fun p q hp hq ↦ fixed p q ⟨hp,hq⟩ t.val origin.val)
    (R.j t a) (R.j t b) (R.preserves t a) (R.preserves t b)

end CompactIdentifications
end ClassicalFPP.SectionSeven.SignedOrder

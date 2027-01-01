import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagSeparation
import AlgebraicFPP.IntegralFlagOnFace
import AlgebraicFPP.PlaneFlagComparisons

/-! Injectivity on the multiplicity space is equivalent to invertibility at a crossing. -/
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


namespace CompactCoordinates
variable (D : CompactCoordinates κ δ S)

open SectionSix.IntegralDatum Representations
theorem transition_bijective [Module.Finite ℂ F] {R : SectionSix.IntegralDatum}
    {I : Finset (Fin R.f)}
    {α : Representation ℂ K R.LargeSpace} {ρ : Representation ℂ K R.SmallSpace}
    {t : Ray} {a b : Grade c}
    (h : Module.finrank ℂ (D.W a) = Module.finrank ℂ (D.W b))
    (f : S t a ⟶ S t b)
    (W : R.Wall I) (u : ℝ) (hu : W.threshold < u)
    (H : Restrictions (R := R) α ρ ((pointRepresentation (S t a).coaction).comp κ)
      (Representations.linearMap f) (fun z ↦ W.root z) u)
    (hc : InColumns (R := R) α ρ δ) :
    Function.Bijective (D.transition (t := t) (a := a) (b := b) f) := by
  have hj : Function.Injective (compactMultiplicityMap κ δ f) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro j hj
    apply H.kernel W u hu hc j
    intro v
    exact DFunLike.congr_fun hj v
  have hi : Function.Injective (D.transition (t := t) (a := a) (b := b) f) :=
    (D.identify t b).injective.comp (hj.comp (D.identify t a).symm.injective)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi⟩

#print axioms transition_bijective
end CompactCoordinates
end ClassicalFPP.SectionSeven.SignedOrder

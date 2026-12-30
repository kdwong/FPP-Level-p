import AlgebraicFPP.SpinCompactCocycle
import ClassicalFPP.LanglandsImageMultiplicity
import ClassicalFPP.ProductRationalIsotypic

/-! Compact multiplicities in the common realization at the initial parameter. -/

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

/-- For each parabolic the compact restrictions are identified by maps preserving
the evaluation to the fixed inducing space. -/
structure CompactIdentifications (ev : ∀ t a, (S t a).V →ₗ[ℂ] E) where
  j : ∀ t a,
    letI := (S t a).coaction
    letI := (S origin a).coaction
    TauCeti.Comodule.Hom ℂ A (S t a).V (S origin a).V
  bijective : ∀ t a, Function.Bijective (j t a)
  preserves : ∀ t a v, ev origin a (j t a v) = ev t a v

namespace CompactIdentifications

def identify (R : CompactIdentifications ev) (t : Ray) (a : Grade c) :
    δ.IntertwiningMap ((pointRepresentation (S t a).coaction).comp κ) ≃ₗ[ℂ]
      δ.IntertwiningMap ((pointRepresentation (S origin a).coaction).comp κ) :=
  multiplicityPostEquiv δ (pointEquivOfBijectiveRationalHom κ
    (S t a).coaction (S origin a).coaction (R.j t a) (R.bijective t a))

def coordinates (R : CompactIdentifications ev)
    (hfin : ∀ a, FiniteDimensional ℂ
      (δ.IntertwiningMap ((pointRepresentation (S origin a).coaction).comp κ))) :
    CompactCoordinates κ δ S where
  W a := δ.IntertwiningMap ((pointRepresentation (S origin a).coaction).comp κ)
  finite := hfin
  identify := R.identify (κ := κ) (δ := δ)

end CompactIdentifications
end ClassicalFPP.SectionSeven.SignedOrder

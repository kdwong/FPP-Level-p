import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagOrdered
import AlgebraicFPP.SpinTransitionOrigin

/-! The actual operator in the common compact coordinates. -/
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

variable (U : CompactIdentifications ev)
  (hfin : ∀ a, FiniteDimensional ℂ
    (δ.IntertwiningMap ((pointRepresentation (S origin a).coaction).comp κ)))

local notation "D" => U.coordinates (κ := κ) (δ := δ) hfin
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)


abbrev toOrigin (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (t : Ray) (a : Grade c) :=
  pointEquivOfBijectiveRationalHom κ
    (S t a).coaction (S origin a).coaction (U.j t a) (U.bijective t a)

abbrev inPicture (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) {t : Ray} {a b : Grade c}
    (f : S t a ⟶ S t b) :=
  (U.toOrigin κ t b).toIntertwiningMap.comp
    ((restrictMorphism κ f).comp (U.toOrigin κ t a).symm.toIntertwiningMap)

theorem transition_in_picture {t : Ray} {a b : Grade c} (f : S t a ⟶ S t b) :
    (D).transition f = IntertwiningMap.llcomp δ _ _ (U.inPicture κ (t := t) (a := a) (b := b) f) := by
  apply LinearMap.ext
  intro x
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  rfl

#print axioms transition_in_picture
end CompactIdentifications
end ClassicalFPP.SectionSeven.SignedOrder

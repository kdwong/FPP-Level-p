import AlgebraicFPP.SpinCompactIdentifications

/-! On the common compact realization, a morphism compatible with evaluation
identifications induces the original map on each multiplicity space. -/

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

/-- A commutative square on the standard representations yields the same
operator on the compact multiplicity space at the initial parameter. -/
theorem transition_origin (t : Ray) (a b : Grade c)
    (u : S t a ⟶ S t b) (v : S origin a ⟶ S origin b)
    (h : ∀ x, linearMap v (R.j t a x) = R.j t b (linearMap u x)) :
    (D).transition u = compactMultiplicityMap κ δ v := by
  apply LinearMap.ext
  intro z
  obtain ⟨f,rfl⟩ := ((D).identify t a).surjective z
  refine (LinearMap.congr_fun ((D).transition_commutes u) f).symm.trans ?_
  change (R.identify (κ := κ) (δ := δ) t b) (compactMultiplicityMap κ δ u f) =
    compactMultiplicityMap κ δ v ((R.identify (κ := κ) (δ := δ) t a) f)
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact (h (f x)).symm

end CompactIdentifications
end ClassicalFPP.SectionSeven.SignedOrder

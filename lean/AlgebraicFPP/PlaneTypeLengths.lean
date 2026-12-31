import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTypeSpectrum

/-! The shifted compact norm on the odd orthogonal factor and the even circles. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

namespace PlaneRotation
open PlaneInduction CompactPlane TauCeti.Comodule
variable {r b : ℕ} {T : Fin r → AlgebraicGroupLieAlgebra ℂ A}
  {J : Representations.{0} A₀} (i : Fin r)

/-- Restrict the weights on the product of the circles with Spin(2b+1)
to the diagonal circle at the distinguished index. The signs of the
other circle coordinates are unrestricted. -/
def oddBox (w : ℝ) (m : Fin b → ℕ) (y : ↥(others i i) → ℤ) : Set (Fin r → ℂ) :=
  {q | (∀ j : ↥(others i i), q j.val = (y j:ℂ) ∨ q j.val = -(y j:ℂ)) ∧
    ∃ u σ : ℝ, |u| = |w| ∧ (∀ h : 0 < b, |σ| ≤ m ⟨0,h⟩ + (1/2:ℝ)) ∧ q i = ((u+σ:ℝ):ℂ)}

def endLength (w : ℝ) (m : Fin b → ℕ) (y : ↥(others i i) → ℤ) : ℝ :=
  w^2 + oddNorm m + ((∑ j, (y j)^2 : ℤ):ℝ)

theorem to_odd_test (w : ℝ) (m : Fin b → ℕ) (y : ↥(others i i) → ℤ) (z : Fin r → ℤ)
    (h : (fun j ↦ (z j:ℂ)) ∈ oddBox i w m y) :
    z ∈ oddTest (Remaining i i) i b (endLength i w m y) := by
  obtain ⟨hy,u,σ,hu,hσ,e⟩ := h
  dsimp only at hy e
  refine ⟨m,u,σ,hσ,?_,?_⟩
  · have he : (z i : ℝ) = u+σ := by exact_mod_cast e
    rw [he]
  have hc : cost (Remaining i i) z = ∑ j, (y j)^2 := by
    apply Finset.sum_congr rfl
    intro j _
    change (z j.val)^2 = _
    rcases hy j with hh|hh
    · rw [show z j.val = y j by exact_mod_cast hh]
    rw [show z j.val = -y j by exact_mod_cast hh,neg_sq]
  have hw : u^2 = w^2 := by rw [← sq_abs,hu,sq_abs]
  rw [hc,hw]
  exact le_rfl

theorem Minimum.odd_length {i : Fin r} {d : ℝ}
    (h : Minimum J T (oddTest (Remaining i i) i b) d)
    (w : ℝ) (m : Fin b → ℕ) (y : ↥(others i i) → ℤ)
    (hv : ContainsWeights T J (oddBox i w m y)) : d ≤ endLength i w m y :=
  h _ (spectrum_of_weights T J _ _ hv (to_odd_test i w m y))

#print axioms Minimum.odd_length
end PlaneRotation
end ClassicalFPP.SectionSeven

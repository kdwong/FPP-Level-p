import SharedGK.Modules.Basic
import ClassicalFPP.PairKernels

noncomputable section
open CategoryTheory

set_option autoImplicit false
namespace ClassicalFPP.Representations

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation]
    {X Y : Representations.{0} P}

/-- Equality on one nonzero vector of a simple source suffices for
equality of two morphisms of the pair. -/
theorem hom_eq_of_simple_vector (hX : X.IsIrreducible)
    (f g : X ⟶ Y) {v : X.V} (hv : v ≠ 0) (h : linearMap f v = linearMap g v) :
    f = g := by
  letI := X.coaction
  let N := linearKernel (f - g)
  have hm : v ∈ N.carrier := by
    change linearMap f v - linearMap g v = 0
    exact sub_eq_zero.mpr h
  rcases hX.2 N.carrier N.stable with hN | hN
  · exact (hv ((TauCeti.Subcomodule.toSubmodule_eq_bot.mpr hN :
      N.carrier.toSubmodule = ⊥).le hm)).elim
  apply hom_ext
  apply LinearMap.ext
  intro x
  have hx : x ∈ N.carrier := hN ▸ TauCeti.Subcomodule.mem_top x
  exact sub_eq_zero.mp (show linearMap f x - linearMap g x = 0 from hx)

end ClassicalFPP.Representations

import ClassicalFPP.NormalizedCompactIntegral
import ClassicalFPP.CompactHomAveraging
import ClassicalFPP.PairCategory

/-! Compact retractions and tangent actions. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {X Y : Representations.{0} P}

/-- A compact retraction of an embedding intertwines the infinitesimal
action in every compact direction. -/
theorem tangent_retraction (hred : IsLinearlyReductive.{0} A)
    (i : X ⟶ Y) (hi : Function.Injective (linearMap i)) :
    ∃ r : Y.V →ₗ[ℂ] X.V, (∀ v, r (linearMap i v) = v) ∧
      ∀ (t : AlgebraicGroupLieAlgebra ℂ A) v,
        r (Y.action (P.inclusion t) v) = X.action (P.inclusion t) (r v) := by
  let I := CompactHecke.normalizedLeftIntegral R.separates hred
  obtain ⟨r,hr,he⟩ := CompactHecke.exists_colinear_generalized_inverse X.coaction Y.coaction
    R.separates I.val I.property.1 I.property.2 (linearMap i) (morphism_intertwines i).2.symm
  refine ⟨r,fun v ↦ hi (he v),?_⟩
  letI := X.coaction
  letI := Y.coaction
  let f : TauCeti.Comodule.Hom ℂ A Y.V X.V := ⟨r,hr⟩
  intro t v
  rw [X.differential,Y.differential]
  exact (differential_natural t f v).symm

end Representations

end ClassicalFPP

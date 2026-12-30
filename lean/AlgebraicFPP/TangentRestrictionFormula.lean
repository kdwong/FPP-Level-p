import SharedGK.Modules.Basic
import ClassicalFPP.ProductCoordinateTangent
import ClassicalFPP.CorestrictionTensor

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing


/-- Restriction of a rational representation differentiates to
composition with the map of tangent Lie algebras. -/
theorem restricted_differential {C D V : Type*}
    [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    [AddCommGroup V] [Module ℂ V] (f : C →ₐc[ℂ] D)
    (d : TauCeti.Comodule ℂ C V) (E : AlgebraicGroupLieAlgebra ℂ D) :
    (letI := corestrictRationalComodule f.toCoalgHom d; lieAction V E) =
    (letI := d; lieAction V (coordinateTangentMap f E)) := by
  apply LinearMap.ext
  intro v
  change LinearMap.tensorComponent (tangentFunctional D E)
      ((corestrictRationalComodule f.toCoalgHom d).coact v) =
    LinearMap.tensorComponent (tangentFunctional C (coordinateTangentMap f E)) (d.coact v)
  rw [coordinateTangentMap_functional]
  exact corestrict_coactComponent f.toCoalgHom d (tangentFunctional D E) v

end ClassicalFPP.CompactFactor

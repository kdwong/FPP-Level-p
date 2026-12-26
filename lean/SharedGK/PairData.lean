import SharedGK.Admissibility

/-! Coordinate data of a Lie algebra with compact adjoint coaction. -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g V : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]

namespace GKCoordinates

/-- Calculations with arbitrary bialgebras, for instance a pullback along
a homomorphism with noninjective differential, also make sense in the absence
of a Harish–Chandra pair. A presentation, whenever one exists, is compulsory. -/
inductive Realization (P : GKCoordinates A g) where
  | algebraic (R : P.Presentation)
  | schematic (h : ¬ Nonempty P.Presentation)

open scoped Classical in
def realization (P : GKCoordinates A g) : P.Realization :=
  if h : Nonempty P.Presentation then .algebraic h.some else .schematic h

end GKCoordinates

/-- Adjoint coaction and inclusion, together with the specified group if available. -/
structure PairCoordinates (A g : Type*) [CommRing A] [Bialgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] extends GKCoordinates A g where
  realization : toGKCoordinates.Realization := toGKCoordinates.realization

end ClassicalFPP

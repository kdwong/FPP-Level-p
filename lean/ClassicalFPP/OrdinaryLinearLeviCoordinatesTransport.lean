import ClassicalFPP.OrdinaryLinearLeviCoordinates

/-! The same linear-Levi coordinates under equality of algebraic pairs. -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.OrdinaryInduction.LinearLeviCoordinates

universe u
variable {O g Q : Type u} [CommRing O] [HopfAlgebra ℝ O]
  [LieRing g] [LieAlgebra ℂ g] [Fintype Q] [DecidableEq Q]
  {F : Q → Type u} [∀ q, Fintype (F q)] [∀ q, DecidableEq (F q)]
  {P P' : PairCoordinates (ℂ ⊗[ℝ] O) g}

/-- Transport along equality retains the actual factor maps. -/
def changePair (h : P = P') (C : LinearLeviCoordinates F P) : LinearLeviCoordinates F P' where
  dimensions := C.dimensions
  planeIndex := C.planeIndex
  lieEquiv := C.lieEquiv
  matrix := C.matrix
  points := C.points
  points_matrix := C.points_matrix
  inclusion := by cases h; exact C.inclusion
  adjoint := by cases h; exact C.adjoint
  compact := C.compact
  compact_matrix := C.compact_matrix

/-- The explicit coordinates agree with transport of the entire original
coordinate datum along equality of pairs. -/
theorem changePair_eq_transport (h : P = P') (C : LinearLeviCoordinates F P) :
    changePair h C = h ▸ C := by
  cases h
  rfl

theorem changePair_matrix (h : P = P') (C : LinearLeviCoordinates F P) (q : Q) :
    (changePair h C).matrix q = C.matrix q := by
  cases h
  rfl

theorem changePair_plane (h : P = P') (C : LinearLeviCoordinates F P)
    (q : LinearLeviPlaneIndices F) :
    plane F P' (changePair h C) q = plane F P C q := by
  cases h
  rfl

theorem changePair_compactParameter (h : P = P') (C : LinearLeviCoordinates F P)
    (q : LinearLeviPlaneIndices F) :
    compactParameter F P' (changePair h C) q = compactParameter F P C q := by
  cases h
  rfl

theorem changePair_compact (h : P = P') (C : LinearLeviCoordinates F P)
    (q : LinearLeviPlaneIndices F) :
    (changePair h C).compact q = C.compact q := by
  cases h
  rfl

end ClassicalFPP.OrdinaryInduction.LinearLeviCoordinates

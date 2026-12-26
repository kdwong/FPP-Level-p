import ClassicalFPP.OrdinaryLinearLeviCoordinates

/-! Equality of algebraic pairs retains the same linear-Levi coordinates. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.OrdinaryInduction.LinearLeviCoordinates

variable {O g Q : Type} [CommRing O] [HopfAlgebra ℝ O]
    [LieRing g] [LieAlgebra ℂ g] [Fintype Q] [DecidableEq Q]
    {F : Q → Type} [∀ q, Fintype (F q)] [∀ q, DecidableEq (F q)]
    {P R : PairCoordinates (ℂ ⊗[ℝ] O) g}

def transport (h : P = R) (C : LinearLeviCoordinates F P) : LinearLeviCoordinates F R :=
  h ▸ C

theorem transport_plane (h : P = R) (C : LinearLeviCoordinates F P)
    (q : LinearLeviPlaneIndices F) :
    plane F R (transport h C) q = plane F P C q := by cases h; rfl

theorem transport_compactParameter (h : P = R) (C : LinearLeviCoordinates F P)
    (q : LinearLeviPlaneIndices F) :
    compactParameter F R (transport h C) q = compactParameter F P C q := by cases h; rfl

theorem transport_compact (h : P = R) (C : LinearLeviCoordinates F P) :
    (transport h C).compact = C.compact := by cases h; rfl

end ClassicalFPP.OrdinaryInduction.LinearLeviCoordinates

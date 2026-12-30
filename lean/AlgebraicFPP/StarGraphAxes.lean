import SharedGK.Modules.Basic
import AlgebraicFPP.StarLattice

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

namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open ABPTV SectionSeven SectionSix LieAlgebra Matrix
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)

local notation "I" => Fin n ⊕ Fin n
local notation "γ" => CoordinateConjugation.complexification A

/-- On the two maximal isotropic subspaces the diagonal characters
are respectively the coordinate characters and their negatives. -/
def signedAxis (i : Fin n) (k : I) : ℤ :=
  Sum.elim (fun j ↦ if i = j then 1 else 0) (fun j ↦ if i = j then -1 else 0) k

theorem signed_axis (i : Fin n) :
    (C.phi ((C.axes i).val.val)).val =
      diagonal (fun k ↦ (signedAxis i k : ℂ)) := by
  refine (C.compact_diagonal (C.axes i)).trans ?_
  apply congrArg diagonal
  funext k
  cases k with
  | inl j =>
    change C.basis j (C.axes i) = _
    rw [C.basis_axes]
    by_cases h : i = j <;> simp [signedAxis, h]
  | inr j =>
    change (-C.basis j) (C.axes i) = _
    rw [LinearMap.neg_apply, C.basis_axes]
    by_cases h : i = j <;> simp [signedAxis, h]

theorem signed_axis_double (i : Fin n) :
    (C.phi ((2 : ℂ) • (C.axes i).val.val)).val =
      (2 : ℂ) • diagonal (fun k ↦ (signedAxis i k : ℂ)) := by
  rw [map_smul]
  exact congrArg ((2 : ℂ) • ·) (C.signed_axis i)

end ClassicalFPP.SectionEight.StarCoordinates

import SharedGK.Modules.Basic
import AlgebraicFPP.CartanInclusionReal
import ClassicalFPP.SectionEightRealMatrixCoordinates
import ClassicalFPP.SectionEightCoordinates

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

/-- The compact differential is skew Hermitian for the real structure
of the quaternionic orthogonal group. -/
theorem compact_tangent_adjoint
    (hP : P.AdjointDefinedOverReal) (M : RealMatrixCoordinates P n) (h : C.phi = M.phi)
    (t : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :
    (C.phi (P.inclusion ((γ).tangent t))).val =
      -(C.phi (P.inclusion t)).val.conjTranspose := by
  have ht : P.inclusion t ∈ P.k := by
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact ⟨t,rfl⟩
  have hk : matrixTheta side (M.phi (P.inclusion t)).val = (M.phi (P.inclusion t)).val := by
    rw [← M.theta, (cartan_compact_iff_complexTheta_fixed P _).mp ht]
  rw [h, ← ABPTV.InvariantDifferentials.inclusion_real P hP]
  refine (M.real (P.inclusion t)).trans (congrArg Neg.neg ?_)
  apply (matrixTheta_eq_self_iff _ _).mpr
  intro i j hij
  rw [Matrix.conjTranspose_apply,(matrixTheta_eq_self_iff _ _).mp hk j i hij.symm,star_zero]

end ClassicalFPP.SectionEight.StarCoordinates

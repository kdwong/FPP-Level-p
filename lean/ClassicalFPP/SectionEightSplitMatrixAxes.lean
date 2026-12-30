import ClassicalFPP.SectionEightRealMatrixCoordinates
import ClassicalFPP.SectionEightSplitParabolic

/-! The real split axes of the quaternionic orthogonal matrix realization. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open Matrix SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ}

namespace StarCoordinates
variable (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "J" => Fin n ⊕ Fin n
local notation "R₀" => orthogonalPairingRootVector (opposite (n := n)) opposite_twice

private theorem root_adjoint (i j : J) :
    (R₀ i j).val.conjTranspose = (R₀ j i).val := by
  change (Matrix.single i j (1:ℂ) -
    Matrix.single (opposite j) (opposite i) 1).conjTranspose = _
  rw [conjTranspose_sub,conjTranspose_single,conjTranspose_single,star_one]
  rfl

theorem splitAxis_hermitian (i : Fin r) :
    (C.phi (C.splitAxis hd i)).val.conjTranspose = (C.phi (C.splitAxis hd i)).val := by
  rw [splitAxis,splitPositive,splitNegative,positivePlane,negativePlane,map_add,
    C.phi.apply_symm_apply,C.phi.apply_symm_apply]
  let a : J := .inl (planeFirst hd i)
  let b : J := .inr (planeSecond hd i)
  change ((R₀ a b).val + (R₀ b a).val).conjTranspose = (R₀ a b).val + (R₀ b a).val
  rw [conjTranspose_add,root_adjoint,root_adjoint,add_comm]

/-- In the given real matrix coordinates the normalized root vectors
already give real split axes, with no change of the compact Cartan. -/
theorem splitAxis_real_matrix (M : RealMatrixCoordinates P n) (hφ : C.phi = M.phi) (i : Fin r) :
    complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i := by
  have hr (x : ℂ ⊗[ℝ] g) : (C.phi (complexificationConjugation g x)).val =
      -matrixTheta side ((C.phi x).val.conjTranspose) := by rw [hφ,M.real]
  apply C.phi.injective
  apply Subtype.ext
  change (C.phi (complexificationConjugation g (C.splitAxis hd i))).val = (C.phi (C.splitAxis hd i)).val
  rw [hr,C.splitAxis_hermitian,← C.theta,C.splitAxis_theta,map_neg]
  exact neg_neg _

end StarCoordinates

end ClassicalFPP.SectionEight

import ClassicalFPP.SectionFourZeroSplitProjection
import ClassicalFPP.SectionFourZeroPrincipalNormalization

/-! Actual continuous inducing characters on the original split minimal parabolic. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (r : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "B" => ZeroSignCoordinateAlgebra r
local notation "S" => zeroSplitParabolic r
local notation "Q" => zeroSplitParabolicPair r

/-- Conjugation by a finite sign point fixes the actual split diagonal projection. -/
theorem zeroSplitProjection_atPoint (p : B →ₐ[ℂ] ℂ) (X : S) :
    zeroSplitProjection r (atPoint p (Q).adjoint X) = zeroSplitProjection r X := by
  have he := (atPoint_natural p (S).incl.toLinearMap (zeroSplitParabolicPair_adjoint r) X).symm
  change (atPoint p (Q).adjoint X).val = atPoint p (zeroSignAmbientPair r).adjoint X.val at he
  funext i
  change (symplecticComplexification (atPoint p (Q).adjoint X).val).val (.inl i) (.inl i) =
    (symplecticComplexification X.val).val (.inl i) (.inl i)
  rw [he, zeroSignAmbient_matrix_atPoint, Matrix.mul_diagonal, Matrix.diagonal_mul]
  calc
    _ = (zeroSignPointDiagonal r p (.inl i) * zeroSignPointDiagonal r p (.inl i)) *
        (symplecticComplexification X.val).val (.inl i) (.inl i) := by ring
    _ = _ := by rw [zeroSignPointDiagonal_square, one_mul]

/-- The genuine split parameter acts on the minimal real parabolic by
evaluation on its split-Cartan projection and is trivial on the finite compact subgroup. -/
def zeroSplitParameterCharacter (ν : Module.Dual ℂ (Fin r → ℂ)) : PairCharacter (Q) where
  value := 1
  differential :=
    { toLinearMap := ν.comp (zeroSplitProjection r).toLinearMap
      map_lie' := by
        intro x y
        change ν ((zeroSplitProjection r) ⁅x, y⁆) = _
        rw [(zeroSplitProjection r).map_lie]
        simp only [Ring.lie_def, mul_comm, sub_self, map_zero] }
  adjoint := by
    intro x
    apply tensor_eq_of_algebraicPoints (zeroSign_algebraicPointsSeparate r)
    intro p
    rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id,
      LinearMap.tensorComponent_tmul]
    change ν (zeroSplitProjection r (atPoint p (Q).adjoint x)) = p 1 • ν (zeroSplitProjection r x)
    rw [zeroSplitProjection_atPoint, map_one, one_smul]
  tangent := by
    intro D
    have hi : (Q).inclusion D = 0 := (congrArg (Q).inclusion (zeroSign_tangent_eq_zero D)).trans
      (map_zero (Q).inclusion)
    have hf : tangentFunctional B D = 0 := by rw [zeroSign_tangent_eq_zero D]; rfl
    rw [hi, map_zero, hf]
    rfl

/-- The continuous split parameter and its actual inducing character,
with the surjective split projection proved from the real matrix Cartan. -/
def zeroOrdinarySplitData : OrdinaryInduction.SplitData (zeroOrdinaryNormalizedData r) (Fin r → ℂ) where
  projection := (zeroSplitProjection r).toLinearMap
  projection_surjective := zeroSplitProjection_surjective r
  character := zeroSplitParameterCharacter r
  compact_trivial := fun _ ↦ rfl
  differential := fun _ _ ↦ rfl

end ClassicalFPP.SectionFour

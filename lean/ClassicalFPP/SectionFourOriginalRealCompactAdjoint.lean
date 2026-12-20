import ClassicalFPP.CompactRealPoints
import ClassicalFPP.SectionFourCompactOriginalAdjoint

/-! The adjoint action of the actual real compact points in defining
symplectic coordinates. -/

noncomputable section

open AlgebraicGeometry Scheme WithConv
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFour

variable (n : ℕ)

local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "K" => points ℝ (Spec (CommRingCat.of A₀)) ℝ
local notation "ε" => CompactRealPoints.pointHom A₀
local notation "χ" => (Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).symm
local notation "Idx" => Fin n ⊕ Fin n

/-- The defining matrix of a real compact point is obtained by evaluating
the original real regular matrix entries at that point. -/
def originalRealCompactPointMatrix (k : K) : Matrix Idx Idx ℝ :=
  (compactSymplecticGenericMatrix n).map (χ k).ofConv

private theorem compactSymplecticDefiningPoints_realEvaluation (p : WithConv (A₀ →ₐ[ℝ] ℝ)) :
    (compactSymplecticDefiningPoints n (complexPointHom A₀ p)).val.val =
      ((compactSymplecticGenericMatrix n).map p.ofConv).map Complex.ofRealHom := by
  rw [compactSymplecticDefiningPoints_matrix]
  ext i j
  change complexPoint A₀ p.ofConv ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix n i j) =
    (p.ofConv (compactSymplecticGenericMatrix n i j) : ℂ)
  exact one_mul _

theorem compactSymplecticDefiningPoints_realPoint (k : K) :
    (compactSymplecticDefiningPoints n (ε k)).val.val =
      (originalRealCompactPointMatrix n k).map Complex.ofRealHom :=
  compactSymplecticDefiningPoints_realEvaluation n (χ k)

/-- The rational adjoint action at a real compact point is conjugation
by its original real matrix, extended to the complex Lie algebra. -/
theorem compactOriginalAdjoint_realPoint (k : K)
    (Y : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :
    (symplecticComplexification (atPoint (ε k).ofConv (compactOriginalAdjoint n) Y)).val =
      (originalRealCompactPointMatrix n k).map Complex.ofRealHom *
        (symplecticComplexification Y).val *
          (((compactSymplecticGenericMatrix n).map ((χ k)⁻¹).ofConv).map Complex.ofRealHom) := by
  rw [compactOriginalAdjoint_atPoint, compactSymplecticDefiningPoints_realPoint]
  have h : ε k = complexPointHom A₀ (χ k) := rfl
  rw [h, ← map_inv (complexPointHom A₀), compactSymplecticDefiningPoints_realEvaluation]

end ClassicalFPP.SectionFour

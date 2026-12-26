import ClassicalFPP.SectionFiveQuaternionicOrdinarySharedDiagonal
import ClassicalFPP.DiagonalLaurentFrontTangent

/-! The shared inducing torus has the prescribed Cartan tangent in both compact factors. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "A₁" => quaternionicCompactCoordinateAlgebra (s + m)
local notation "A₂" => quaternionicCompactCoordinateAlgebra s
local notation "φ" => quaternionicResidualOrdinarySharedDiagonalCoordinate s m
local notation "i₁" => productCoordinateInl A₁ A₂
local notation "i₂" => productCoordinateInr A₁ A₂
local notation "q₁" => quaternionicCompactDiagonalCoordinate (s + m)
local notation "q₂" => quaternionicCompactDiagonalCoordinate s
local notation "a" => diagonalLaurentFrontRestriction s m

private theorem sharedDiagonal_left : (φ).comp (i₁) = (a).comp (q₁) := by
  apply BialgHom.ext
  intro x
  change (φ) ((i₁) x) = (a) ((q₁) x)
  calc
    _ = (φ) (productCoordinateTensorEquiv A₁ A₂ (x ⊗ₜ[ℂ] 1)) :=
      congrArg (φ) (productCoordinateTensorEquiv_inl A₁ A₂ x).symm
    _ = (a) ((q₁) x) * (q₂) 1 :=
      productCoordinateLift_tmul A₁ A₂ ((a).comp (q₁)) (q₂) x 1
    _ = _ := by rw [map_one, mul_one]

private theorem sharedDiagonal_right : (φ).comp (i₂) = q₂ := by
  apply BialgHom.ext
  intro y
  change (φ) ((i₂) y) = (q₂) y
  calc
    _ = (φ) (productCoordinateTensorEquiv A₁ A₂ (1 ⊗ₜ[ℂ] y)) :=
      congrArg (φ) (productCoordinateTensorEquiv_inr A₁ A₂ y).symm
    _ = (a) ((q₁) 1) * (q₂) y :=
      productCoordinateLift_tmul A₁ A₂ ((a).comp (q₁)) (q₂) 1 y
    _ = _ := by rw [map_one, map_one, one_mul]

/-- A shared torus coordinate differentiates to the same positive Cartan
coordinate in the first compact factor. -/
theorem quaternionicResidualOrdinarySharedDiagonal_tangent_left (i : Fin s) :
    quaternionicCompactDefiningLieEquiv (s + m)
      (coordinateTangentMap (i₁) (coordinateTangentMap (φ) (diagonalLaurentTangent i))) =
        (minusculeDiagonal (Pi.single (i.castAdd m) 1)).val := by
  have hc := LieHom.congr_fun (coordinateTangentMap_comp (i₁) (φ)) (diagonalLaurentTangent i)
  calc
    _ = quaternionicCompactDefiningLieEquiv (s + m)
        (coordinateTangentMap ((φ).comp (i₁)) (diagonalLaurentTangent i)) :=
      congrArg (quaternionicCompactDefiningLieEquiv (s + m)) hc.symm
    _ = quaternionicCompactDefiningLieEquiv (s + m)
        (coordinateTangentMap ((a).comp (q₁)) (diagonalLaurentTangent i)) :=
      congrArg (fun f ↦ quaternionicCompactDefiningLieEquiv (s + m)
        (coordinateTangentMap f (diagonalLaurentTangent i))) (sharedDiagonal_left s m)
    _ = quaternionicCompactDefiningLieEquiv (s + m)
        (coordinateTangentMap (q₁) (coordinateTangentMap (a) (diagonalLaurentTangent i))) :=
      congrArg (quaternionicCompactDefiningLieEquiv (s + m))
        (LieHom.congr_fun (coordinateTangentMap_comp (q₁) (a)) (diagonalLaurentTangent i))
    _ = _ := by rw [diagonalLaurentFrontRestriction_tangent]; exact quaternionicCompactDiagonalCoordinate_tangent _ _

/-- The second compact factor has the same shared torus coordinate tangent. -/
theorem quaternionicResidualOrdinarySharedDiagonal_tangent_right (i : Fin s) :
    quaternionicCompactDefiningLieEquiv s
      (coordinateTangentMap (i₂) (coordinateTangentMap (φ) (diagonalLaurentTangent i))) =
        (minusculeDiagonal (Pi.single i 1)).val := by
  have hc := LieHom.congr_fun (coordinateTangentMap_comp (i₂) (φ)) (diagonalLaurentTangent i)
  calc
    _ = quaternionicCompactDefiningLieEquiv s
        (coordinateTangentMap ((φ).comp (i₂)) (diagonalLaurentTangent i)) :=
      congrArg (quaternionicCompactDefiningLieEquiv s) hc.symm
    _ = quaternionicCompactDefiningLieEquiv s
        (coordinateTangentMap (q₂) (diagonalLaurentTangent i)) :=
      congrArg (fun f ↦ quaternionicCompactDefiningLieEquiv s
        (coordinateTangentMap f (diagonalLaurentTangent i))) (sharedDiagonal_right s m)
    _ = _ := quaternionicCompactDiagonalCoordinate_tangent _ _

end ClassicalFPP.SectionFive

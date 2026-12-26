import ClassicalFPP.ProductCoordinateBialgebra
import ClassicalFPP.DiagonalLaurentFrontRestriction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryTorusFactors

/-! The shared diagonal torus as a rational restriction of the original compact product. -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
variable (s m : ℕ)
local notation "A₁" => quaternionicCompactCoordinateAlgebra (s + m)
local notation "A₂" => quaternionicCompactCoordinateAlgebra s
local notation "A" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "T" => DiagonalLaurentCoordinate (Fin s)
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
private local instance : CommRing A := inferInstance
private local instance : Algebra ℂ A := inferInstance
private local instance : Module ℂ A := Algebra.toModule
private local instance : HopfAlgebra ℂ A := inferInstance

/-- The inducing line torus is diagonal in both original compact factors;
the residual coordinates in the positive factor are equal to one. -/
def quaternionicResidualOrdinarySharedDiagonalCoordinate : A →ₐc[ℂ] T :=
  productCoordinateLift A₁ A₂
    ((diagonalLaurentFrontRestriction s m).comp (quaternionicCompactDiagonalCoordinate (s + m)))
    (quaternionicCompactDiagonalCoordinate s)

/-- Every complex point of this rational torus restriction is precisely
the established actual inducing diagonal point in the original compact group. -/
theorem quaternionicResidualOrdinarySharedDiagonalCoordinate_point (z : Fin s → ℂˣ) :
    (SectionFour.diagonalLaurentEvaluation s z).comp
        (quaternionicResidualOrdinarySharedDiagonalCoordinate s m).toAlgHom =
      (quaternionicResidualOrdinaryDiagonalPoint s m z (fun _ ↦ 1)).comp (r).toAlgHom := by
  let p := (quaternionicResidualOrdinaryDiagonalPoint s m z (fun _ ↦ 1)).comp (r).toAlgHom
  let z' := fun j : Fin (s + m) ↦ Sum.elim z (fun _ : Fin m ↦ 1) (finSumFinEquiv.symm j)
  have hl (x : ℂ ⊗[ℝ] A₁) :
      p (productCoordinateInl A₁ A₂ x) = quaternionicCompactDiagonalPoint (s + m) z' x :=
    AlgHom.congr_fun (quaternionicResidualOrdinaryDiagonalPoint_left s m z (fun _ ↦ 1)) x
  have hr (y : ℂ ⊗[ℝ] A₂) :
      p (productCoordinateInr A₁ A₂ y) = quaternionicCompactDiagonalPoint s z y :=
    AlgHom.congr_fun (quaternionicResidualOrdinaryDiagonalPoint_right s m z (fun _ ↦ 1)) y
  apply AlgHom.ext
  intro a
  obtain ⟨t, rfl⟩ := (productCoordinateTensorEquiv A₁ A₂).surjective a
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    change (SectionFour.diagonalLaurentEvaluation s z)
      (productCoordinateLift A₁ A₂
        ((diagonalLaurentFrontRestriction s m).comp (quaternionicCompactDiagonalCoordinate (s + m)))
        (quaternionicCompactDiagonalCoordinate s)
        (productCoordinateTensorEquiv A₁ A₂ (x ⊗ₜ[ℂ] y))) =
      p (productCoordinateTensorEquiv A₁ A₂ (x ⊗ₜ[ℂ] y))
    rw [productCoordinateLift_tmul, map_mul, productCoordinateTensorEquiv_tmul, map_mul, hl, hr]
    have hf := AlgHom.congr_fun (diagonalLaurentFrontRestriction_evaluation s m z)
      (quaternionicCompactDiagonalCoordinate (s + m) x)
    exact congrArg₂ (fun u v : ℂ ↦ u * v) hf rfl

end ClassicalFPP.SectionFive

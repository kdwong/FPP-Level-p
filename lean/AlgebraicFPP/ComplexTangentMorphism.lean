import SharedGK.Modules.Basic
import AlgebraicFPP.RealInvariantDerivation
import AlgebraicFPP.RegularDifferential

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open Langlands.LinearAlgebraicGroups
open ClassicalLinearRealGroup
variable {G A B : Type} [CommRing G] [HopfAlgebra ℝ G] [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B]

local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)
local notation "Gℂ" => ℂ ⊗[ℝ] G

private theorem extend_real_bracket (D E : 𝔤₀) :
    extend_real_tangent ⁅D,E⁆ = ⁅extend_real_tangent D,extend_real_tangent E⁆ := by
  apply Subtype.ext
  apply Derivation.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add t u ht hu => rw [map_add,map_add,ht,hu]
  | tmul z a =>
    change z ⊗ₜ[ℝ] (D.val (E.val a) - E.val (D.val a)) =
      z ⊗ₜ[ℝ] D.val (E.val a) - z ⊗ₜ[ℝ] E.val (D.val a)
    exact TensorProduct.tmul_sub _ _ _

private theorem complex_linear_bracket {g h : Type} [LieRing g] [LieAlgebra ℝ g]
    [LieRing h] [LieAlgebra ℂ h] [Module ℝ h] [IsScalarTower ℝ ℂ h]
    (f : g →ₗ[ℝ] h) (hf : ∀ X Y, f ⁅X,Y⁆ = ⁅f X,f Y⁆) (x y : ℂ ⊗[ℝ] g) :
    (f.liftBaseChange ℂ) ⁅x,y⁆ = ⁅(f.liftBaseChange ℂ) x,(f.liftBaseChange ℂ) y⁆ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add,add_lie,hx,hz]
  | tmul z D =>
    induction y using TensorProduct.induction_on with
    | zero => rw [← lie_skew,zero_lie,neg_zero,map_zero,lie_zero]
    | add y t hy ht =>
      rw [← lie_skew,add_lie,neg_add,lie_skew,lie_skew,map_add,hy,ht,map_add,lie_add]
    | tmul w E =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul,LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul,LinearMap.liftBaseChange_tmul,
        smul_lie,lie_smul,smul_smul]
      exact congrArg ((z*w) • ·) (hf D E)

/-- Extension of scalars on invariant derivations is a Lie homomorphism. -/
def complex_tangent : (ℂ ⊗[ℝ] AlgebraicGroupLieAlgebra ℝ G) →ₗ⁅ℂ⁆
    AlgebraicGroupLieAlgebra ℂ (Gℂ) where
  toLinearMap := real_tangent_linear.liftBaseChange ℂ
  map_lie' {x y} :=
    complex_linear_bracket (real_tangent_linear (G := G)) extend_real_bracket x y

theorem complex_tangent_evaluation (X : 𝔤) (a : G) :
    tangentFunctional (Gℂ) (complex_tangent X) (1 ⊗ₜ[ℝ] a) = differential a X := by
  induction X using TensorProduct.induction_on with
  | zero =>
    rw [map_zero,map_zero]
    change Coalgebra.counit (R := ℂ) (0 : Gℂ) = 0
    exact map_zero _
  | add X Y hx hy =>
    rw [map_add,map_add,← hx,← hy]
    exact map_add (Coalgebra.counit (R := ℂ))
      ((complex_tangent X).val (1 ⊗ₜ[ℝ] a)) ((complex_tangent Y).val (1 ⊗ₜ[ℝ] a))
  | tmul z D =>
    rw [differential_tmul]
    change Coalgebra.counit (R := ℂ) (z • ((1 : ℂ) ⊗ₜ[ℝ] D.val a)) = _
    rw [map_smul,smul_eq_mul]
    simp [TensorProduct.counit_tmul,Algebra.smul_def]

end InvariantDifferentials
end ABPTV
end ClassicalFPP

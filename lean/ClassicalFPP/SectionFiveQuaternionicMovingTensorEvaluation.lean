import ClassicalFPP.SectionFiveQuaternionicSplitHermitianCoefficient
import ClassicalFPP.TensorReorderedEvaluation

/-! The original moving evaluation in the prescribed compact tensor coordinates. -/

noncomputable section
open LieAlgebra ClassicalFPP.SectionSix
open scoped TensorProduct InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "E₁" => (Fin (s + m) ⊕ Fin (s + m) → ℂ)
local notation "E₂" => (Fin s ⊕ Fin s → ℂ)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)

/-- This is the original moving trace on the original noncompact summand,
followed by the prescribed inducing map. The middle interchange is fixed. -/
def quaternionicMovingTensorEvaluation
    {W Z : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (I : Finset (Fin s)) (f : W →ₗ[ℂ] Z) : E₁ ⊗[ℂ] (W ⊗[ℂ] E₂) →ₗ[ℂ] Z :=
  let ζ := (quaternionicMovingBlockTrace m I).comp
    ((P).p.subtype.comp (originalQuaternionicNoncompactTensorEquiv (s + m) s).toLinearMap)
  let e := (TensorProduct.congr (LinearEquiv.refl ℂ E₁)
    (TensorProduct.comm ℂ W E₂)).trans (TensorProduct.assoc ℂ E₁ E₂ W).symm
  (TensorProduct.lid ℂ Z).toLinearMap.comp ((TensorProduct.map ζ f).comp e.toLinearMap)

theorem quaternionicMovingTensorEvaluation_tmul
    {W Z : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (I : Finset (Fin s)) (f : W →ₗ[ℂ] Z) (a : E₁) (u : W) (b : E₂) :
    quaternionicMovingTensorEvaluation s m I f (a ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] b)) =
      quaternionicMovingBlockTrace m I
        (originalQuaternionicNoncompactTensorEquiv (s + m) s (a ⊗ₜ[ℂ] b)).val • f u := rfl

private local instance coordinateCore (r : ℕ) :
    InnerProductSpace.Core ℂ (Fin r ⊕ Fin r → ℂ) :=
  positiveHermitianCore (finiteCoordinateHermitianForm (Fin r ⊕ Fin r))
    (finiteCoordinateHermitianForm_symm _) (finiteCoordinateHermitianForm_positive _)
private local instance coordinateNormed (r : ℕ) :
    NormedAddCommGroup (Fin r ⊕ Fin r → ℂ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
private local instance coordinateSeminormed (r : ℕ) :
    SeminormedAddCommGroup (Fin r ⊕ Fin r → ℂ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
private local instance coordinateInner (r : ℕ) :
    InnerProductSpace ℂ (Fin r ⊕ Fin r → ℂ) :=
  InnerProductSpace.ofCore inferInstance

/-- The abstract adjoint argument computes this actual original evaluation;
its functional is the exact original split tensor, with no normalization factor. -/
theorem quaternionicMovingTensorEvaluation_eq_reordered
    {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Z] [Module ℂ Z] (I : Finset (Fin s)) (f : W →ₗ[ℂ] Z) :
    quaternionicMovingTensorEvaluation s m I f =
      tensorReorderedEvaluation (quaternionicResidualSplitTensor s m (quaternionicMovingLineParameters I)) f := by
  apply TensorProduct.ext'
  intro a u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | tmul u b =>
    rw [quaternionicMovingTensorEvaluation_tmul, tensorReorderedEvaluation_tmul,
      quaternionicMovingBlockTrace_tensor_inner]

end ClassicalFPP.SectionFive

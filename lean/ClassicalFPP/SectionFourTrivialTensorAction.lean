import ClassicalFPP.SectionFourTrivialUpperAction
import ClassicalFPP.SectionFourTrivialDetection

/-! The detected tensor constituent in the actual enlarged standard family. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

section UpperEvaluation

variable {n : ℕ}

local notation "K" => originalSymplecticCartanPair n
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "B" => symmetricMatrices (Fin n)
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

private def nativeUpperMap : B →ₗ[ℂ] g :=
  (originalNativeSymplecticMatrixCoordinates n).lie.symm.toLinearMap.comp symplecticUpper

/-- The upper noncompact action after a compact map into a module,
followed by a specified linear evaluation from the module. -/
def upperTensorActionEvaluation (Y : Representations (K).pairCoordinates)
    {U F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup F] [Module ℂ F]
    (j : U →ₗ[ℂ] Y.V) (ε : Y.V →ₗ[ℂ] F) : U ⊗[ℂ] B →ₗ[ℂ] F :=
  ε.comp ((TensorProduct.lift Y.action.toLinearMap).comp
    ((TensorProduct.map (nativeUpperMap (n := n)) j).comp (TensorProduct.comm ℂ U B).toLinearMap))

@[simp] theorem upperTensorActionEvaluation_tmul (Y : Representations (K).pairCoordinates)
    {U F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup F] [Module ℂ F]
    (j : U →ₗ[ℂ] Y.V) (ε : Y.V →ₗ[ℂ] F) (u : U) (X : B) :
    upperTensorActionEvaluation (n := n) Y j ε (u ⊗ₜ[ℂ] X) =
      ε (Y.action ((originalNativeSymplecticMatrixCoordinates n).lie.symm (symplecticUpper X)) (j u)) := by
  simp only [upperTensorActionEvaluation, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul, nativeUpperMap,
    LieHom.coe_toLinearMap]
  rfl

end UpperEvaluation

/-- A pointwise difference proportional to the moving diagonal trace gives
the corresponding difference of linear maps on the tensor product. -/
theorem upperTensorActionEvaluation_sub_of_tmul {r : ℕ}
    (Y₀ Y₁ : Representations (originalSymplecticCartanPair (r + 1)).pairCoordinates)
    {U F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup F] [Module ℂ F]
    (i₀ : U →ₗ[ℂ] Y₀.V) (i₁ : U →ₗ[ℂ] Y₁.V)
    (ε₀ : Y₀.V →ₗ[ℂ] F) (ε₁ : Y₁.V →ₗ[ℂ] F)
    (E : Finset (Fin (r + 1))) (s : ℂ)
    (h : ∀ (X : symmetricMatrices (Fin (r + 1))) (u : U),
      let T := (originalNativeSymplecticMatrixCoordinates (r + 1)).lie.symm (symplecticUpper X)
      ε₁ (Y₁.action T (i₁ u)) - ε₀ (Y₀.action T (i₀ u)) =
        (s * ∑ i ∈ E, X.val i i) • ε₀ (i₀ u)) :
    upperTensorActionEvaluation (n := r + 1) Y₁ i₁ ε₁ -
      upperTensorActionEvaluation (n := r + 1) Y₀ i₀ ε₀ =
      s • movingLineTensorEvaluation (n := r) E (ε₀.comp i₀) := by
  apply TensorProduct.ext'
  intro u X
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, upperTensorActionEvaluation_tmul,
    movingLineTensorEvaluation_tmul, LinearMap.comp_apply, smul_smul]
  exact h X u

end ClassicalFPP.SectionFour

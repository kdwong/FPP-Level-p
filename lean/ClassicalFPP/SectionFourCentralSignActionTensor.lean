import ClassicalFPP.SectionFourCentralMovingAction
import ClassicalFPP.SectionFourSignMovingDual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The evaluated action on the lower noncompact tensor in ordinary induction. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups Module
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

/-- Apply a Lie action to a compact map and evaluate the result against
an inducing linear functional. -/
def ordinaryEvaluatedLieAction
    {g M U V W : Type*} [AddCommGroup g] [Module ℂ g] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (i : M →ₗ[ℂ] g) (e : V →ₗ[ℂ] W) (a : g →ₗ[ℂ] Module.End ℂ V)
    (ℓ : Module.Dual ℂ W) (f : U →ₗ[ℂ] V) : Module.Dual ℂ (M ⊗[ℂ] U) :=
  (ℓ.comp e).comp ((TensorProduct.lift a).comp (TensorProduct.map i f))

/-- A pointwise product formula for the difference of evaluated actions
gives the corresponding product of linear functionals on the tensor. -/
theorem ordinaryEvaluatedLieAction_sub_of_apply
    {g M U V V' W : Type*} [AddCommGroup g] [Module ℂ g] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W]
    (i : M →ₗ[ℂ] g) (e : V →ₗ[ℂ] W) (e' : V' →ₗ[ℂ] W)
    (a : g →ₗ[ℂ] Module.End ℂ V) (a' : g →ₗ[ℂ] Module.End ℂ V')
    (f : U →ₗ[ℂ] V) (f' : U →ₗ[ℂ] V') (ℓ : Module.Dual ℂ W)
    (ψ : Module.Dual ℂ M) (F : U →ₗ[ℂ] W) (v : ℂ)
    (h : ∀ B u, e' (a' (i B) (f' u)) - e (a (i B) (f u)) = (v * ψ B) • F u) :
    ordinaryEvaluatedLieAction i e' a' ℓ f' - ordinaryEvaluatedLieAction i e a ℓ f =
      v • TensorProduct.dualDistrib ℂ M U (ψ ⊗ₜ[ℂ] (ℓ.comp F)) := by
  apply TensorProduct.ext'
  intro B u
  change ℓ (e' (a' (i B) (f' u))) - ℓ (e (a (i B) (f u))) = _
  rw [← map_sub, h, map_smul]
  simp only [LinearMap.smul_apply, TensorProduct.dualDistrib_apply, LinearMap.comp_apply,
    smul_eq_mul, mul_assoc]

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {r : ℕ}
local notation "M" => symmetricMatrices (Fin r)
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "lower" => ((originalNativeSymplecticMatrixCoordinates r).lie.symm.toLinearMap).comp symplecticLower

/-- Evaluate a lower noncompact action and apply one inducing coefficient. -/
def centralSignEvaluatedLowerAction {U V W : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V →ₗ[ℂ] W) (action : g →ₗ[ℂ] Module.End ℂ V)
    (ℓ : Module.Dual ℂ W) (f : U →ₗ[ℂ] V) : Module.Dual ℂ (M ⊗[ℂ] U) :=
  ordinaryEvaluatedLieAction (lower) e action ℓ f

/-- A difference of evaluated actions given on simple tensors by a product
of two linear functionals extends to the corresponding tensor functional. -/
theorem centralSignEvaluatedLowerAction_sub_of_apply {U V V' W : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W]
    (e : V →ₗ[ℂ] W) (e' : V' →ₗ[ℂ] W)
    (a : g →ₗ[ℂ] Module.End ℂ V) (a' : g →ₗ[ℂ] Module.End ℂ V')
    (f : U →ₗ[ℂ] V) (f' : U →ₗ[ℂ] V') (ℓ : Module.Dual ℂ W)
    (ψ : Module.Dual ℂ M) (F : U →ₗ[ℂ] W) (v : ℂ)
    (h : ∀ B u,
      e' (a' ((lower) B) (f' u)) - e (a ((lower) B) (f u)) = ((-v) * ψ B) • F u) :
    centralSignEvaluatedLowerAction e' a' ℓ f' - centralSignEvaluatedLowerAction e a ℓ f =
      (-v) • TensorProduct.dualDistrib ℂ M U (ψ ⊗ₜ[ℂ] (ℓ.comp F)) := by
  exact ordinaryEvaluatedLieAction_sub_of_apply (lower) e e' a a' f f' ℓ ψ F (-v) h

end ClassicalFPP.SectionFour

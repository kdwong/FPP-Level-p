import ClassicalFPP.LieCochainDifferential
import ClassicalFPP.PolynomialCharacterTwist
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section

namespace ClassicalFPP.LieCochain

open Polynomial Matrix

variable {W V : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V] [Module ℂ V]

/-- The coefficient-action part of the Chevalley--Eilenberg differential is
linear in the infinitesimal action. -/
theorem actionDifferential_add (n : ℕ)
    (ρ χ : W →ₗ[ℂ] Module.End ℂ V) :
    actionDifferential (n := n) (ρ + χ) =
      actionDifferential ρ + actionDifferential χ := by
  apply LinearMap.ext
  intro f
  apply AlternatingMap.ext
  intro v
  simp only [actionDifferential_apply, LinearMap.add_apply,
    AlternatingMap.add_apply, Finset.sum_add_distrib, smul_add]

/-- Scalar multiplication of the infinitesimal action scales its
Chevalley--Eilenberg action term. -/
theorem actionDifferential_smul (n : ℕ) (t : ℂ)
    (χ : W →ₗ[ℂ] Module.End ℂ V) :
    actionDifferential (n := n) (t • χ) = t • actionDifferential χ := by
  apply LinearMap.ext
  intro f
  apply AlternatingMap.ext
  intro v
  simp only [actionDifferential_apply, LinearMap.smul_apply,
    AlternatingMap.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm]

/-- A character deformation of the coefficient action changes the entire
Chevalley--Eilenberg differential affinely in the deformation parameter. -/
theorem differential_affine_action (n : ℕ)
    (ρ χ : W →ₗ[ℂ] Module.End ℂ V)
    (b : W →ₗ[ℂ] W →ₗ[ℂ] W) (t : ℂ) :
    differential (ρ + t • χ) b n =
      differential ρ b n + t • actionDifferential χ := by
  cases n with
  | zero =>
      simpa only [differential] using
        (actionDifferential_add 0 ρ (t • χ)).trans
          (congrArg (actionDifferential ρ + ·) (actionDifferential_smul 0 t χ))
  | succ n =>
      simp only [differential, actionDifferential_add, actionDifferential_smul]
      abel

/-- In any two fixed bases, the matrix of the deformed differential is
affine in the same parameter. -/
theorem differential_matrix_affine_action
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (n : ℕ)
    (e₀ : Module.Basis I ℂ (Cochain W V n))
    (e₁ : Module.Basis J ℂ (Cochain W V (n + 1)))
    (ρ χ : W →ₗ[ℂ] Module.End ℂ V)
    (b : W →ₗ[ℂ] W →ₗ[ℂ] W) (t : ℂ) :
    LinearMap.toMatrix e₀ e₁ (differential (ρ + t • χ) b n) =
      LinearMap.toMatrix e₀ e₁ (differential ρ b n) +
        t • LinearMap.toMatrix e₀ e₁ (actionDifferential χ) := by
  rw [differential_affine_action]
  simp

/-- The matrices of the deformed differentials are evaluations of one
polynomial matrix in every cochain degree. -/
theorem exists_polynomial_differential_matrix
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (n : ℕ) (e₀ : Module.Basis I ℂ (Cochain W V n))
    (e₁ : Module.Basis J ℂ (Cochain W V (n + 1)))
    (ρ χ : W →ₗ[ℂ] Module.End ℂ V)
    (b : W →ₗ[ℂ] W →ₗ[ℂ] W) :
    ∃ M : Matrix J I ℂ[X], ∀ t : ℂ,
      M.map (evalRingHom t) =
        LinearMap.toMatrix e₀ e₁ (differential (ρ + t • χ) b n) := by
  let A := LinearMap.toMatrix e₀ e₁ (differential ρ b n)
  let B := LinearMap.toMatrix e₀ e₁ (actionDifferential χ)
  refine ⟨fun i j ↦ C (A i j) + X * C (B i j), fun t ↦ ?_⟩
  rw [differential_matrix_affine_action]
  ext i j
  change (C (A i j) + X * C (B i j)).eval t = A i j + t * B i j
  simp only [eval_add, eval_mul, eval_C, eval_X]

end ClassicalFPP.LieCochain

namespace ClassicalFPP.LieCochain

open Polynomial Matrix

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The action used in the parabolic character deformation is affine on
the fixed inducing vector space. -/
theorem characterTwistAt_toLinearMap (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : L →ₗ⁅ℂ⁆ ℂ) (t : ℂ) :
    (characterTwistAt V σ χ t).toLinearMap =
      σ.toLinearMap + t • χ.toLinearMap.smulRight (1 : Module.End ℂ V) := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro v
  change characterTwistAt V σ χ t x v = _
  rw [characterTwistAt_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, Module.End.one_apply, smul_smul]
  rfl

/-- The Chevalley--Eilenberg differential of the actual inducing character
deformation is affine in the character parameter. -/
theorem differential_characterTwistAt_affine (n : ℕ)
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : L →ₗ⁅ℂ⁆ ℂ)
    (b : L →ₗ[ℂ] L →ₗ[ℂ] L) (t : ℂ) :
    differential (characterTwistAt V σ χ t).toLinearMap b n =
      differential σ.toLinearMap b n +
        t • actionDifferential (χ.toLinearMap.smulRight (1 : Module.End ℂ V)) := by
  rw [characterTwistAt_toLinearMap, differential_affine_action]

/-- In fixed cochain bases, every differential of the established inducing
character deformation is the specialization of one polynomial matrix. -/
theorem exists_polynomial_characterTwist_differential_matrix
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (n : ℕ) (e₀ : Module.Basis I ℂ (Cochain L V n))
    (e₁ : Module.Basis J ℂ (Cochain L V (n + 1)))
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : L →ₗ⁅ℂ⁆ ℂ)
    (b : L →ₗ[ℂ] L →ₗ[ℂ] L) :
    ∃ M : Matrix J I ℂ[X], ∀ t : ℂ,
      M.map (evalRingHom t) =
        LinearMap.toMatrix e₀ e₁
          (differential (characterTwistAt V σ χ t).toLinearMap b n) := by
  obtain ⟨M, hM⟩ := exists_polynomial_differential_matrix n e₀ e₁
    σ.toLinearMap (χ.toLinearMap.smulRight (1 : Module.End ℂ V)) b
  refine ⟨M, fun t ↦ ?_⟩
  rw [characterTwistAt_toLinearMap]
  exact hM t

end ClassicalFPP.LieCochain

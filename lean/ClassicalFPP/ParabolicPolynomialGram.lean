import ClassicalFPP.ParabolicPolynomialHermitianFamily
import Mathlib.Data.Matrix.Mul

noncomputable section

open Polynomial Matrix

namespace ClassicalFPP

variable {J : Type*} [Fintype J]
  {E : ℝ → Type*} [∀ t, AddCommGroup (E t)] [∀ t, Module ℂ (E t)]

/-- Polynomial real parts of pairings between a finite family of vectors give a polynomial
Gram matrix on real linear combinations of those vectors. -/
theorem exists_polynomial_gram (H : ∀ t, E t →ₗ⋆[ℂ] E t →ₗ[ℂ] ℂ)
    (w : ∀ t, J → E t)
    (hpoly : ∀ i j : J, ∃ p : ℝ[X], ∀ t, p.eval t = (H t (w t i) (w t j)).re) :
    ∃ A : Matrix J J ℝ[X], ∀ (t : ℝ) (x y : J → ℝ),
      (H t (∑ i, (x i : ℂ) • w t i) (∑ j, (y j : ℂ) • w t j)).re =
        x ⬝ᵥ (A.map (eval t) *ᵥ y) := by
  classical
  choose p hp using hpoly
  refine ⟨Matrix.of p, fun t x y ↦ ?_⟩
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, Complex.conj_ofReal,
    RingHom.id_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, dotProduct, Matrix.mulVec, Matrix.map_apply,
    Matrix.of_apply, hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end ClassicalFPP

open UniversalEnvelopingAlgebra LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a u v

variable {A₀ B : Type a} {g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)
  (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)

local notation "σ₀" => Q.leviDeterminantTwist σ
local notation "χ" => Q.leviRhoUCharacter
local notation "twist" => fun t : ℝ ↦ characterTwistAt V σ₀ χ (t : ℂ)
local notation "d" => fun t : ℝ ↦ LieHom.comp (twist t) Q.oppositeLeviProjection
local notation "I" => fun t : ℝ ↦ compactLieInducedModule Q.oppositeParabolic (d t)
local notation "j" => fun t : ℝ ↦ compactLieInducedGenerator Q.oppositeParabolic (d t)

/-- A finite collection of fixed enveloping expressions in the inducing vectors
has a real polynomial Gram matrix along the nilradical half-sum deformation. -/
theorem exists_polynomialOppositeGramFamily (hs : b.IsSymm)
    (h : ∀ (x : Q.l) v w, b (σ x v) w = b v (-σ (Q.leviConjugation x) w)) :
    ∃ H : ∀ t : ℝ, I t →ₗ⋆[ℂ] I t →ₗ[ℂ] ℂ,
      (∀ t : ℝ, (H t).IsSymm) ∧
      (∀ (t : ℝ) (u : U) x y, H t (u • x) y = H t x (complexEnvelopingAdjoint g₀ u • y)) ∧
      ∀ {J : Type v} [Fintype J] (u : J → U) (v : J → V),
        ∃ A : Matrix J J ℝ[X], ∀ (t : ℝ) (x y : J → ℝ),
          (H t (∑ i, (x i : ℂ) • (u i • j t (v i)))
            (∑ i, (y i : ℂ) • (u i • j t (v i)))).re =
            x ⬝ᵥ (A.map (eval t) *ᵥ y) := by
  obtain ⟨H, hsym, hinv, hpoly⟩ := Q.exists_polynomialOppositeHermitianFamily σ b hs h
  exact ⟨H, hsym, hinv, fun u v ↦ exists_polynomial_gram H (fun t i ↦ u i • j t (v i))
    (fun i k ↦ hpoly (u i) (u k) (v i) (v k))⟩

end ClassicalFPP.ProperThetaStableParabolic

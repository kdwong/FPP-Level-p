import ClassicalFPP.SectionFourPlaneDiscreteRationalModule
import Mathlib.LinearAlgebra.Basis.Defs

/-! The external tensor product of real discrete planes and a compact
character, specified by a basis and its exact Lie and rational compact
actions. No classification assertion is included in this definition. -/

noncomputable section

open Module ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.OrdinaryInduction

open SectionFour.RealPlane

variable {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [Fintype I] [DecidableEq I]
  {P : GKCoordinates B g} [P.Presentation]

/-- A literal tensor-product realization of discrete planes of lowest
circle weights `±k i`, twisted by the full compact character `chi`.
The defining equations specify the action on every vector, since the
displayed family is a basis. In particular all compact components are
retained. -/
structure DiscretePlaneTensorRealization
    (X : Representations P) (k : I → ℕ)
    (plane : I → g →ₗ⁅ℂ⁆ planeLie)
    (compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B)
    (chi : GroupLike ℂ B) where
  basis : Basis (I → Bool × ℕ) ℂ X.V
  lie : ∀ Z u,
    X.action Z (basis u) = ∑ i,
      Finsupp.linearCombination ℂ
        (fun w : Bool × ℕ ↦ basis (Function.update u i w))
        (planeDiscreteLieAction (k i) (plane i Z)
          (planeDiscreteBasis (u i).1 (u i).2))
  coaction : ∀ u,
    X.coact (basis u) = ∑ t : I → Bool,
      basis (fun i ↦ (t i, (u i).2)) ⊗ₜ[ℂ]
        ((chi : B) * ∏ i, compact i
          (planeOrthogonalPowerCoefficient (k i + 2 * (u i).2) (t i) (u i).1))

namespace DiscretePlaneTensorRealization

variable {X : Representations P} {k : I → ℕ}
  {plane : I → g →ₗ⁅ℂ⁆ planeLie}
  {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {chi : GroupLike ℂ B}

/-- The displayed realization identifies the entire representation
space with the algebraic tensor-product basis of the prescribed
one-factor discrete planes. -/
def equiv (R : DiscretePlaneTensorRealization X k plane compact chi) :
    ((I → Bool × ℕ) →₀ ℂ) ≃ₗ[ℂ] X.V := R.basis.repr.symm

theorem equiv_single (R : DiscretePlaneTensorRealization X k plane compact chi)
    (u : I → Bool × ℕ) : R.equiv (Finsupp.single u 1) = R.basis u := by
  change R.basis.repr.symm (Finsupp.single u 1) = R.basis u
  simpa only [one_smul] using R.basis.repr_symm_single u 1

/-- An element whose projections on all the discrete planes vanish
acts trivially on the untwisted tensor. The line factors contribute
their compact signs only. -/
theorem action_eq_zero_of_plane_projections (R : DiscretePlaneTensorRealization X k plane compact chi)
    (Y : g) (hY : ∀ i, plane i Y = 0) : X.action Y = 0 := by
  apply R.basis.ext
  intro u
  rw [LinearMap.zero_apply, R.lie]
  simp only [hY, map_zero, LinearMap.zero_apply, Finset.sum_const_zero]

/-- A compact point which is the identity on every plane acts by its
line character on the full inducing fibre. -/
theorem atPoint_eq_smul_of_identity_on_planes
    (R : DiscretePlaneTensorRealization X k plane compact chi)
    (hk : ∀ i, 0 < k i) (b : B →ₐ[ℂ] ℂ)
    (hb : ∀ i, planeOrthogonalGenericMatrix.map (b.comp (compact i).toAlgHom) = 1)
    (z : X.V) : atPoint b X.coaction z = b (chi : B) • z := by
  classical
  have h (i : I) (n : ℕ) (t s : Bool) :
      b (compact i (planeOrthogonalPowerCoefficient (k i + 2 * n) t s)) =
        if t = s then 1 else 0 := by
    have hM := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
      M (if t then 0 else 1) (if s then 0 else 1)) (hb i)
    change b (compact i (planeOrthogonalGenericMatrix
      (if t then 0 else 1) (if s then 0 else 1) ^ (k i + 2 * n))) = _
    rw [map_pow, map_pow]
    rw [show b (compact i (planeOrthogonalGenericMatrix (if t then 0 else 1)
      (if s then 0 else 1))) = _ from hM]
    have hk' : k i ≠ 0 := Nat.ne_of_gt (hk i)
    cases t <;> cases s <;> simp [hk']
  have he : atPoint b X.coaction = b (chi : B) • LinearMap.id := by
    apply R.basis.ext
    intro u
    let t₀ : I → Bool := fun i ↦ (u i).1
    change LinearMap.tensorComponent b.toLinearMap (X.coact (R.basis u)) =
      b (chi : B) • R.basis u
    rw [R.coaction, map_sum, Finset.sum_eq_single t₀]
    · simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_mul, map_prod,
        h, t₀, if_true, Finset.prod_const_one, mul_one]
    · intro t ht hne
      simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_mul, map_prod]
      obtain ⟨i, hi⟩ : ∃ i, t i ≠ t₀ i := by
        by_contra! hn
        exact hne (funext hn)
      have hp : (∏ i, b (compact i
          (planeOrthogonalPowerCoefficient (k i + 2 * (u i).2) (t i) (u i).1))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, if_neg hi])
      rw [hp, mul_zero, zero_smul]
    · simp
  exact LinearMap.congr_fun he z

end DiscretePlaneTensorRealization
end ClassicalFPP.OrdinaryInduction

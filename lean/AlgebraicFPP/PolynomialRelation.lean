import SharedGK.Modules.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Specialization of linear relations along an affine line. -/

noncomputable section

open Polynomial

set_option autoImplicit false

namespace ClassicalFPP.PolynomialRelation

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Every scalar coefficient of the section is polynomial in the parameter. -/
def IsSection (x : ℂ → V) : Prop :=
  ∀ f : Module.Dual ℂ V, ∃ p : Polynomial ℂ, ∀ t : ℂ, p.eval t = f (x t)

theorem const (v : V) : IsSection (fun _ ↦ v) :=
  fun f ↦ ⟨C (f v), fun _ ↦ eval_C⟩

theorem IsSection.add {x y : ℂ → V} (hx : IsSection x) (hy : IsSection y) :
    IsSection (fun t ↦ x t + y t) := by
  intro f
  obtain ⟨p, hp⟩ := hx f
  obtain ⟨q, hq⟩ := hy f
  exact ⟨p + q, fun t ↦ by rw [eval_add, hp, hq, map_add]⟩

theorem IsSection.smul {x : ℂ → V} (hx : IsSection x) (c : ℂ) :
    IsSection (fun t ↦ c • x t) := by
  intro f
  obtain ⟨p, hp⟩ := hx f
  exact ⟨c • p, fun t ↦ by rw [eval_smul, hp, map_smul]⟩

theorem IsSection.affine {x : ℂ → V} (hx : IsSection x) (a b : V →ₗ[ℂ] W) :
    IsSection (fun t ↦ a (x t) + t • b (x t)) := by
  intro f
  obtain ⟨p, hp⟩ := hx (f.comp a)
  obtain ⟨q, hq⟩ := hx (f.comp b)
  refine ⟨p + X * q, fun t ↦ ?_⟩
  rw [eval_add, eval_mul, eval_X, hp, hq, map_add, map_smul]
  rfl

variable (D : Set ℂ) (L : ∀ t : ℂ, t ∈ D → Submodule ℂ V)

/-- The subspace of values at zero of sections lying in the prescribed
subspaces at every regular parameter. The origin need not be regular. -/
def specialize : Submodule ℂ V where
  carrier := {v | ∃ x : ℂ → V, IsSection x ∧ x 0 = v ∧ ∀ t (ht : t ∈ D), x t ∈ L t ht}
  zero_mem' := ⟨fun _ ↦ 0, const 0, rfl, fun t ht ↦ (L t ht).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl, h⟩ ⟨y, hy, rfl, k⟩
    exact ⟨_, hx.add hy, rfl, fun t ht ↦ (L t ht).add_mem (h t ht) (k t ht)⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl, h⟩
    exact ⟨_, hx.smul c, rfl, fun t ht ↦ (L t ht).smul_mem c (h t ht)⟩

theorem constant_mem (v : V) (h : ∀ t ht, v ∈ L t ht) :
    v ∈ specialize D L :=
  ⟨fun _ ↦ v, const v, rfl, h⟩

/-- An affine family preserving the regular fibres acts on the
specialized subspace by its constant term. -/
theorem affine_mem (a b : Module.End ℂ V)
    (h : ∀ t ht v, v ∈ L t ht → a v + t • b v ∈ L t ht)
    (v : V) (hv : v ∈ specialize D L) : a v ∈ specialize D L := by
  obtain ⟨x, hx, rfl, hL⟩ := hv
  exact ⟨_, hx.affine a b, by rw [zero_smul, add_zero], fun t ht ↦ h t ht _ (hL t ht)⟩

theorem linear_mem (a : Module.End ℂ V)
    (h : ∀ t ht v, v ∈ L t ht → a v ∈ L t ht)
    (v : V) (hv : v ∈ specialize D L) : a v ∈ specialize D L := by
  refine affine_mem D L a 0 ?_ v hv
  intro t ht w hw
  simpa only [LinearMap.zero_apply, smul_zero, add_zero] using h t ht w hw

/-- Every fixed linear equation valid in infinitely many fibres
is valid at the specialization. -/
theorem equation (hD : D.Infinite) (a b : V →ₗ[ℂ] W)
    (h : ∀ t ht v, v ∈ L t ht → a v = b v)
    (v : V) (hv : v ∈ specialize D L) : a v = b v := by
  obtain ⟨x, hx, rfl, hL⟩ := hv
  by_contra hn
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ (sub_ne_zero.mpr hn)
  obtain ⟨p, hp⟩ := hx (f.comp a)
  obtain ⟨q, hq⟩ := hx (f.comp b)
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hD.mono
    intro t ht
    change p.eval t = q.eval t
    rw [hp, hq, LinearMap.comp_apply, LinearMap.comp_apply, h t ht _ (hL t ht)]
  apply hf
  rw [map_sub, sub_eq_zero]
  subst q
  exact (hp 0).symm.trans (hq 0)

end ClassicalFPP.PolynomialRelation

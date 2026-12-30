import SharedGK.Modules.Basic
import AlgebraicFPP.AngularWeights
import Mathlib.Tactic.LinearCombination

/-! Interpolation on a locally diagonalizable operator modulo a stable subspace. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {Ω : End ℂ V} {D : Set ℂ}

private theorem difference_of_units (t : ℂ) : ∃ a b : ℂˣ, (a : ℂ) - (b : ℂ) = t := by
  by_cases h : t+1 = 0
  · exact ⟨1, Units.mk0 2 two_ne_zero, by
      change (1 : ℂ) - 2 = t
      linear_combination -h⟩
  exact ⟨Units.mk0 (t+1) h, 1, by change t+1-1 = t; ring⟩

/-- If the first operator preserves each eigenspace and the second
is a multiple of the first, the same implication holds for membership
in every invariant subspace. -/
theorem mem_of_spectral_multiple (h : Weights Ω D) (T U : End ℂ V)
    (hT : ∀ z ∈ D, ∀ v, Ω v = z • v → Ω (T v) = z • T v)
    (hm : ∀ z ∈ D, ∃ a : ℂ, ∀ v, Ω v = z • v → U v = a • T v)
    (M : Submodule ℂ V) (hs : M ≤ M.comap Ω) (x : V) (hx : T x ∈ M) : U x ∈ M := by
  have hz (z : ℂ) : ∃ a b : ℂˣ, z ∈ D →
      ∀ v, Ω v = z • v → U v = ((a : ℂ) - (b : ℂ)) • T v := by
    by_cases h' : z ∈ D
    · obtain ⟨t,ht⟩ := hm z h'
      obtain ⟨a,b,hab⟩ := difference_of_units t
      exact ⟨a,b,fun _ ↦ hab.symm ▸ ht⟩
    · exact ⟨1,1,fun h'' ↦ False.elim (h' h'')⟩
  choose f g hg using hz
  have hu (v : V) : U v = h.multiplier f (T v) - h.multiplier g (T v) := by
    induction v using h.induction with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]; abel
    | mem z h' v hv =>
      rw [h.multiplier_apply f z (hT z h' v hv), h.multiplier_apply g z (hT z h' v hv),
        ← sub_smul]
      exact hg z h' v hv
  rw [hu]
  exact M.sub_mem (h.multiplier_mem f M hs _ hx) (h.multiplier_mem g M hs _ hx)

def shift (Ω : End ℂ V) (c : ℂ) : End ℂ V := Ω - c • LinearMap.id

theorem shift_apply (Ω : End ℂ V) (c : ℂ) (x : V) : shift Ω c x = Ω x - c • x := rfl

theorem shift_eigen (Ω : End ℂ V) (c z : ℂ) (v : V) (hv : Ω v = z • v) :
    shift Ω c v = (z-c) • v := by rw [shift_apply,hv,sub_smul]

/-- The largest invariant subspace annihilated by evaluation. -/
def invisible (R : End ℂ V) (e : V →ₗ[ℂ] W) : Submodule ℂ V :=
  ⨅ n : ℕ, LinearMap.ker (e.comp (R^n))

theorem mem_invisible (R : End ℂ V) (e : V →ₗ[ℂ] W) (v : V) :
    v ∈ invisible R e ↔ ∀ n : ℕ, e ((R^n) v) = 0 := by
  rw [invisible,Submodule.mem_iInf]
  rfl

theorem invisible_ker (R : End ℂ V) (e : V →ₗ[ℂ] W) :
    invisible R e ≤ LinearMap.ker e := fun _ hv ↦ (mem_invisible R e _).mp hv 0

theorem invisible_stable (Ω : End ℂ V) (c : ℂ) (e : V →ₗ[ℂ] W) :
    invisible (shift Ω c) e ≤ (invisible (shift Ω c) e).comap Ω := by
  intro v hv
  let R := shift Ω c
  have he (n : ℕ) : e ((R ^ n) v) = 0 := (mem_invisible R e v).mp hv n
  apply (mem_invisible R e (Ω v)).mpr
  intro n
  have h : e ((R ^ n) (R v)) = 0 := by
    have hh := he (n+1)
    rw [pow_succ] at hh
    exact hh
  have h' : Ω v = R v + c • v := (sub_eq_iff_eq_add.mp (shift_apply Ω c v).symm)
  rw [h', map_add, map_smul, map_add, map_smul, he, h, smul_zero, add_zero]

end ClassicalFPP.OrdinaryInduction.Angular.Sphere

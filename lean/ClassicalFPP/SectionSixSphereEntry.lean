import ClassicalFPP.SectionSixSphereMatrix
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic.LinearCombination

/-! The normalized end operator on the constants and the linear spherical harmonics. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix.Sphere

variable {d : ℕ}

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ K V} {v : V} {ε : Dual ℂ V}
  {q : K → Option (Fin d) → ℂ} {u : ℂ}

/-- Evaluation in the common compact realization of the two inductions.
Only the restriction of the infinitesimal action to the rank-one
Lie algebra enters the identities. -/
structure Action (u : ℂ) (σ : Representation ℂ K V) (v : V) (ε : Dual ℂ V)
    (q : K → Option (Fin d) → ℂ) where
  Γ : Mat d →ₗ[ℂ] Module.End ℂ V
  split : ε.comp (Γ (H d)) = (u + halfTrace d) • ε
  unipotent : ∀ i, ε.comp (Γ (nil i)) = 0
  compact : ∀ i, Γ (rotation i) v = 0
  covariance : ∀ k, (σ k).comp (Γ (H d)) = (Γ (direction (q k))).comp (σ k)

theorem Action.formula (G : Action u σ v ε q) (hv : ∀ k, σ k v = v) (he : ε v = 1)
    (k : K) : ε (σ k (G.Γ (H d) v)) = (u + (d : ℂ) / 2) * q k none := by
  have hn (i : Fin d) : ε (G.Γ (boost (some i)) v) = 0 := by
    have hi := LinearMap.congr_fun (G.unipotent i) v
    simpa only [nil, map_add, LinearMap.comp_apply, LinearMap.add_apply, G.compact,
      add_zero, LinearMap.zero_apply] using hi
  have hh := LinearMap.congr_fun G.split v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, he, mul_one,
    halfTrace_eq] at hh
  have hc := LinearMap.congr_fun (G.covariance k) v
  simp only [LinearMap.comp_apply, hv] at hc
  rw [hc]
  simp only [direction, map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, hn, hh, zero_mul, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]

/-- The linear harmonics are spanned by the compact translates of
the distinguished coordinate function. -/
def LinearHarmonic (σ : Representation ℂ K V) (ε : Dual ℂ V)
    (q : K → Option (Fin d) → ℂ) (f : V) : Prop :=
  (fun k ↦ ε (σ k f)) ∈ Submodule.span ℂ (Set.range fun l : K ↦ fun k : K ↦ q (k * l) none)

theorem Action.harmonic (G : Action u σ v ε q) (hv : ∀ k, σ k v = v) (he : ε v = 1)
    (hs : ∀ w, (∀ k, ε (σ k w) = 0) → w = 0)
    (G' : Action (-u) σ v ε q) (A : Module.End ℂ V) (ha : A v = v)
    (hK : ∀ k, A.comp (σ k) = (σ k).comp A)
    (hH : A.comp (G.Γ (H d)) = (G'.Γ (H d)).comp A)
    {f : V} (hf : LinearHarmonic σ ε q f) :
    (u + (d : ℂ) / 2) • A f = (-u + (d : ℂ) / 2) • f := by
  let T : V →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun w k ↦ ε (σ k w)
      map_add' := fun w w' ↦ funext fun k ↦ by simp
      map_smul' := fun c w ↦ funext fun k ↦ by simp }
  have hinj : Function.Injective T := (injective_iff_map_eq_zero _).mpr
    fun w h ↦ hs w (congrFun h)
  have hpair (g : K → ℂ) (hg : g ∈ Submodule.span ℂ
      (Set.range fun l : K ↦ fun k : K ↦ q (k * l) none)) :
      ∃ w : V, T w = (u + (d : ℂ) / 2) • g ∧ T (A w) = (-u + (d : ℂ) / 2) • g := by
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨l, rfl⟩ := h
      have hc (x : ℂ) (B : Action x σ v ε q) :
          T (σ l (B.Γ (H d) v)) = (x + (d : ℂ) / 2) • (fun k ↦ q (k * l) none) := by
        funext k
        change ε (σ k (σ l (B.Γ (H d) v))) = (x + (d : ℂ) / 2) * q (k * l) none
        rw [← Module.End.mul_apply, ← map_mul, B.formula hv he]
      refine ⟨_, hc u G, ?_⟩
      have h₁ := LinearMap.congr_fun (hK l) (G.Γ (H d) v)
      have h₂ := LinearMap.congr_fun hH v
      simp only [LinearMap.comp_apply, ha] at h₁ h₂
      rw [h₁, h₂]
      exact hc _ G'
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha₁, ha₂⟩ := hx
      obtain ⟨b, hb₁, hb₂⟩ := hy
      exact ⟨a + b, by rw [map_add, ha₁, hb₁, smul_add],
        by rw [map_add, map_add, ha₂, hb₂, smul_add]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha₁, ha₂⟩ := hx
      exact ⟨c • a, by rw [map_smul, ha₁, smul_comm],
        by rw [map_smul, map_smul, ha₂, smul_comm]⟩
  obtain ⟨w, hw, hw'⟩ := hpair (T f) hf
  rw [← map_smul] at hw hw'
  rw [← map_smul, ← hinj hw, hinj hw']

end ClassicalFPP.SectionSix.Sphere

namespace ClassicalFPP.SectionSix

open Sphere

/-- A nonzero linear harmonic in the common compact realization.
The sign in the target records the choice of Weyl representative. -/
inductive SphereEntry (d : ℕ) (u b c : ℂ) : Prop where
  | mk {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
      (σ : Representation ℂ K V) (v : V) (ε : Dual ℂ V)
      (q : K → Option (Fin d) → ℂ)
      (hv : ∀ k, σ k v = v) (he : ε v = 1)
      (hs : ∀ w, (∀ k, ε (σ k w) = 0) → w = 0)
      (G : Action u σ v ε q) (G' : Action (-u) σ v ε q)
      (A : Module.End ℂ V) (ha : A v = v)
      (hK : ∀ k, A.comp (σ k) = (σ k).comp A)
      (hH : A.comp (G.Γ (H d)) = (G'.Γ (H d)).comp A)
      (f : V) (hf : LinearHarmonic σ ε q f) (hn : f ≠ 0)
      (hc : A (b • f) = (-c) • f)

theorem SphereEntry.coefficient {d : ℕ} {u b c : ℂ} (F : SphereEntry d u b c) :
    (u + (d : ℂ) / 2) * c = (u - (d : ℂ) / 2) * b := by
  cases F with
  | mk σ v ε q hv he hs G G' A ha hK hH f hf hn hc =>
    have hh := G.harmonic hv he hs G' A ha hK hH hf
    have h := congrArg (fun y ↦ (u + (d : ℂ) / 2) • y) hc
    rw [map_smul, smul_comm, hh, smul_smul, smul_smul] at h
    have ht := smul_left_injective ℂ hn h
    linear_combination ht

end ClassicalFPP.SectionSix

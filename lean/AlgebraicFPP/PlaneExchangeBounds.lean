import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeObstruction

/-! Consequences of (17) for a compact submodule of an arbitrary exchange. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    (d : Mat →ₗ⁅ℂ⁆ End ℂ W) {s t : ℂ} {v : W}

variable {F : Type} [AddCommGroup F] [Module ℂ F] (φ : W →ₗ[ℂ] F) {σ u : ℂ}


variable {r m : ℕ} {l : Fin r → ℕ} {i k j : Fin r}
    {x : Fin r → ℝ} {h y b : ℝ} {d φ}

/-- The weights in a compact subspace, with the spectator coordinates
still in the prescribed discrete-series strings. -/
def Bound (l : Fin r → ℕ) (j i k : Fin r) (p q : ℤ) : Prop :=
  ∃ z, Polytope l {j} z ∧ |z i| = |p| ∧ |z k| = |q| ∧
      ∀ a, a ≠ i → a ≠ k → (l a : ℤ) ≤ |z a|

theorem Bound.total {p q : ℤ} (B : Bound l j i k p q) (hne : i ≠ k) :
    |p| + |q| ≤ (l i : ℤ) + l k + 1 := by
  obtain ⟨z,hz,hi,hk,hs⟩ := B
  simpa only [hi,hk,allowance_singleton,if_pos j.isLt] using hz.pair i k hne hs

theorem Bound.axis {p q : ℤ} (B : Bound l j i k p q) (hl : Antitone l) (hk : l k ≤ l i) :
    |p| ≤ (l i : ℤ) + 1 ∧ ((l i : ℤ) < |p| → l i ≤ l j) := by
  obtain ⟨z,hz,hi,_,hs⟩ := B
  obtain ⟨n,hn,hb⟩ := hz.axis hl i (fun a ha ↦ hs a (by rintro rfl; omega)
    (by rintro rfl; omega))
  rw [hi,allowance_singleton] at hb
  split at hb
  · next hh => exact ⟨hb,fun _ ↦ hn ▸ hl (show j ≤ n by omega)⟩
  omega

theorem Bound.discrete {p q : ℤ} (B : Bound l j i k p q) (hne : i ≠ k)
    (hp : ∃ n : ℕ, |p| = (l i : ℤ) + 2*n)
    (hq : ∃ n : ℕ, |q| = (l k : ℤ) + 2*n) :
    |p| = l i ∧ |q| = l k := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  have := B.total hne
  omega

/-- Retain the actual compact subspace. Only two raising operators
need preserve it. -/
structure Trial (l : Fin r → ℕ) (j i k : Fin r) (d : Mat →ₗ⁅ℂ⁆ End ℂ W)
    (v : W) : Prop where
  weight : Wt d (l i) (l k) v
  compact : ∃ C : Submodule ℂ W, v ∈ C ∧ (∀ w ∈ C, d X w ∈ C) ∧ (∀ w ∈ C, d U w ∈ C) ∧
    ∀ (p q : ℤ) w, w ∈ C → Wt d p q w → w ≠ 0 → Bound l j i k p q

theorem Trial.top (H : Trial l j i k d v) (hne : i ≠ k) (hl : Antitone l) (hk : l k ≤ l i) :
    d X v = 0 ∧ d U (d U v) = 0 ∧ (d U v ≠ 0 → l i ≤ l j) := by
  obtain ⟨C,hv,hX,hU,he⟩ := H.compact
  refine ⟨?_,?_,fun nz ↦ ?_⟩
  · by_contra nz
    have := (he (l i + 1) (l k + 1) _ (hX _ hv)
      (H.weight.byX.at_eq (by push_cast;ring) (by push_cast;ring)) nz).total hne
    simp only [abs_eq_max_neg] at this
    omega
  · by_contra nz
    have := ((he (l i + 2) (l k - 2) _ (hU _ (hU _ hv))
      (H.weight.byU.byU.at_eq (by push_cast;ring) (by push_cast;ring)) nz).axis hl hk).1
    rw [abs_eq_max_neg] at this
    omega
  apply ((he (l i + 1) (l k - 1) _ (hU _ hv)
    (H.weight.byU.at_eq (by push_cast;ring) (by push_cast;ring)) nz).axis hl hk).2
  rw [abs_eq_max_neg]
  omega

#print axioms Trial.top
end ClassicalFPP.SectionSeven.PlaneExchange

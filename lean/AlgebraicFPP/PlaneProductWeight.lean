import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneJointProjection

/-! Restriction to simultaneous weights of the two compact rows. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 690000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
namespace CompactPlane
variable {r : ℕ} {l : Fin r → ℕ}
  {V X Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

variable {j : Fin r} {T : Fin r → End ℂ Y}

def increment (l : Fin r → ℕ) (j : Fin r) (i : Fin r) := l i + if i = j then 1 else 0

theorem increment_row (l : Fin r → ℕ) (j : Fin r) :
    highestRow (increment l j) ∅ = highestRow l {j} := by
  funext i
  by_cases h : i = j <;> simp [highestRow,increment,h] <;> omega

def WeightBound (l : Fin r → ℕ) (j : Fin r) (T : Fin r → End ℂ Y) :=
  ∀ (z : Fin r → ℤ) y, y ≠ 0 → (∀ i, T i y = (z i:ℂ) • y) → Polytope l {j} z

/-- Every nonzero linear image contains the nonzero image of a pure
weight vector, with the two signed weights distinguished. -/
def WeightSpan (l : Fin r → ℕ) (j : Fin r) (T : Fin r → End ℂ Y) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (p : Y →ₗ[ℂ] W), p ≠ 0 →
    ∃ (q : Fin r → ℂ) (y : Y), (∀ i, T i y = q i • y) ∧ p y ≠ 0 ∧
      ∀ z : Fin r → ℤ, (∀ i, q i = z i) → Nonempty (PairedWeight l {j} z)

variable {I : Type} [Fintype I] {θ : ℂ} {u : V}
    (D : EvenRow (increment l j) u)
    (G : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X)
    (e : PairedAxes r I) (he : θ*θ = -1)
    (b : V ⊗[ℂ] X →ₗ[ℂ] Y) (hs : Function.Surjective b)
    (H : Fin r → End ℂ V) (hH : D.HasTorus H)
    (h : ∀ i v x, (2:ℂ) • T i (b (v ⊗ₜ[ℂ] x)) =
      b (H i v ⊗ₜ[ℂ] x) + b (v ⊗ₜ[ℂ] spinWeightOp G e θ i x))

include hH h he hs
theorem compact_span : WeightSpan l j T := by
  intro W _ _ p hp
  obtain ⟨y,hyn⟩ : ∃ y, p y ≠ 0 := by
    by_contra! h₀
    exact hp (LinearMap.ext h₀)
  let a := p.comp b
  obtain ⟨v,x,hn⟩ : ∃ v x, a (v ⊗ₜ[ℂ] x) ≠ 0 := by
    by_contra! h₀
    have ha : a = 0 := TensorProduct.ext' h₀
    obtain ⟨w,rfl⟩ := hs y
    exact hyn (LinearMap.congr_fun ha w)
  obtain ⟨w,v,hv,hn⟩ := D.component (TensorProduct.curry a) (v := v) (fun eq ↦ hn (LinearMap.congr_fun eq x))
  obtain ⟨x,hx⟩ : ∃ x, (TensorProduct.curry a) v x ≠ 0 := by
    by_contra! h₀
    exact hn (LinearMap.ext h₀)
  obtain ⟨s,x,hs₁,hx,hne⟩ := polarization.component G e θ he ((TensorProduct.curry a) v) hx Finset.univ
  let q := fun i ↦ ((w i:ℂ) + (s i:ℂ)) / 2
  let t := b (v ⊗ₜ[ℂ] x)
  have ht (i) : T i t = q i • t := by
    have hh := h i v x
    simp only [hH _ _ hv,spinWeightOp_eigen G e he (hs₁ i) (hx i (Finset.mem_univ _)),
      TensorProduct.smul_tmul,TensorProduct.tmul_smul,map_smul] at hh
    change (2:ℂ) • T i t = (w i:ℂ) • t + (s i:ℂ) • t at hh
    unfold q
    calc
      _ = (1/2:ℂ) • (2:ℂ) • T i t := by module
      _ = _ := by rw [hh]; module
  have hw : D.space w ≠ ⊥ := by
    intro hf
    rw [hf,Submodule.mem_bot] at hv
    exact hn (by rw [hv,map_zero])
  refine ⟨q,t,ht,hne,fun z hnz ↦ ?_⟩
  refine ⟨⟨_,(increment_row l j) ▸ D.diagram,w,s,hw,hs₁,fun i ↦ ?_⟩⟩
  have hh : (2:ℂ) * z i = (w i:ℂ) + s i := by
    rw [← hnz i]
    unfold q
    ring
  exact_mod_cast hh

theorem compact_weight (z : Fin r → ℤ) (y : Y) (hy : y ≠ 0)
    (hz : ∀ i, T i y = (z i:ℂ) • y) : Nonempty (PairedWeight l {j} z) := by
  obtain ⟨p,hp⟩ := joint T (fun i ↦ (z i:ℂ)) Finset.univ
  have hyn : p y ≠ 0 := by
    rw [hp _ _ hz,if_pos (by simp)]
    exact hy
  obtain ⟨q,t,ht,hne,hw⟩ := compact_span D G e he b hs H hH h p
    (fun eq ↦ hyn (LinearMap.congr_fun eq y))
  apply hw
  have heq : ∀ i ∈ Finset.univ, q i = (z i:ℂ) := by
    by_contra hh
    exact hne ((hp q t ht).trans (if_neg hh))
  exact fun i ↦ heq i (Finset.mem_univ i)

theorem weight_bound (hl : ∀ i, 2 ≤ l i) : WeightBound l j T := by
  intro z y hy hz
  exact (compact_weight D G e he b hs H hH h z y hy hz).some.polytope hl

#print axioms weight_bound
end CompactPlane
end ClassicalFPP.SectionSeven

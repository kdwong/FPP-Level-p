import AlgebraicFPP.UnitarySingularWeights

/-! Stability of the spectral subspace under the three homogeneous parts. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySingular
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (H : Module.End ℂ V) (f : V →ₗ[ℂ] ℂ) (c : ℂ)

variable {H f c} {T : Module.End ℂ V} {t : ℂ}

/-- A homogeneous operator for the three-step grading preserves
the indicated subspace if its evaluation depends on the original
evaluation on each weight space, and a lowering operator vanishes
after evaluation at the initial weight. -/
theorem preserves_upper (ht : t = -1 ∨ t = 0 ∨ t = 1)
    (hT : ⁅H,T⁆ = t • T)
    (he : ∀ a : ℂ, ∀ v : V, H v = a • v → f v = 0 → f (T v) = 0)
    (h₀ : t = -1 → ∀ v : V, H v = c • v → f (T v) = 0) :
    ∀ v, v ∈ upperSpace H f c → T v ∈ upperSpace H f c := by
  suffices upperSpace H f c ≤ (upperSpace H f c).comap T from fun _ hv ↦ this hv
  apply Submodule.span_le.mpr
  rintro v ⟨a,ha,hf⟩
  apply Submodule.mem_comap.mpr
  refine Submodule.subset_span ⟨t+a,?_,?_⟩
  · rw [Ring.lie_def] at hT
    have e := LinearMap.congr_fun hT v
    rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
      LinearMap.smul_apply,ha,map_smul] at e
    rw [add_smul]
    exact sub_eq_iff_eq_add.mp e
  intro hn
  obtain ⟨n,rfl⟩ := hf (fun hz ↦ hn (he a v ha hz))
  rcases ht with ht|ht|ht
  · cases n with
    | zero =>
      rw [Nat.cast_zero,add_zero] at ha
      exact (hn (h₀ ht v ha)).elim
    | succ n => exact ⟨n,by rw [ht,Nat.cast_succ]; ring⟩
  · exact ⟨n,by rw [ht,zero_add]⟩
  exact ⟨n+1,by rw [ht,Nat.cast_succ]; ring⟩

end UnitarySingular

end ClassicalFPP

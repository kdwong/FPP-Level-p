import AlgebraicFPP.BalancedTraceSign

/-! A trace on the starting line suffices to detect a positive value of the composite. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The trace comparison is needed only against the starting line.
The coefficient map may have a kernel and the form may be singular. -/
theorem Boundary.positive_pairing {x : ι → ℝ} {i : ι} {a : ℝ}
    (h : Boundary x i) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (R : Submodule ℝ V) (T : Module.End ℝ V) (hT : ∀ v ∈ R, T v ∈ R)
    (q : V →ₗ[ℝ] (ι → ℝ)) (hq : ∀ v ∈ R, q (T v) = step x a (q v))
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ v w, H v w = H w v)
    (had : ∀ v w, H (T v) w = H v (T w))
    (e : V) (he : e ∈ R) (ho : q e = 1)
    (c : ℝ) (hc : 0 < c) (ht : ∀ v ∈ R, H e v = c * total (q v)) :
    ∃ v ∈ R, 0 < H v (T v) := by
  let S : Submodule ℝ V :=
    { carrier := {v | v ∈ R ∧ ∀ w ∈ R, q w = 0 → H v w = 0}
      zero_mem' := ⟨R.zero_mem,fun w _ _ ↦ by simp⟩
      add_mem' := fun hu hv ↦ ⟨R.add_mem hu.1 hv.1,fun w hw hz ↦ by
        rw [map_add,LinearMap.add_apply,hu.2 w hw hz,hv.2 w hw hz,add_zero]⟩
      smul_mem' := fun b _ hu ↦ ⟨R.smul_mem b hu.1,fun w hw hz ↦ by
        rw [map_smul,LinearMap.smul_apply,hu.2 w hw hz,smul_zero]⟩ }
  have he' : e ∈ S :=
    ⟨he,fun w hw hz ↦ by rw [ht w hw,hz,map_zero,mul_zero]⟩
  have hs' (v : V) (hv : v ∈ S) : T v ∈ S := by
    refine ⟨hT v hv.1,fun w hw hz ↦ ?_⟩
    rw [had,hv.2 (T w) (hT w hw) (by rw [hq w hw,hz,map_zero])]
  have hq' (u) (hu : u ∈ S.map q) : step x a u ∈ S.map q := by
    obtain ⟨v,hv,rfl⟩ := hu
    exact ⟨T v,hs' v hv,hq v hv.1⟩
  obtain ⟨_,⟨v,hv,rfl⟩,_,⟨w,hw,rfl⟩,ev,ew,hn⟩ :=
    h.negative_in_subspace ha (ha'.trans_lt h.half) (S.map q) hq' ⟨e,he',ho⟩
  let t := (x i - a) * (x i + a - 1)
  have hf (z : V) (hz : z ∈ S) (u b : V) (hu : u ∈ R) (hb : b ∈ R)
      (eq : equation x a (x i) (q u) = q b) :
      t * H z u - H z (T u) = H z b := by
    have hz' := hz.2 (t • u - T u - b)
      (R.sub_mem (R.sub_mem (R.smul_mem t hu) (hT u hu)) hb) (by
        unfold t
        rw [map_sub,map_sub,map_smul,hq u hu,← equation_apply,eq,sub_self])
    rw [map_sub,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hz'
    exact hz'
  have hvv : H v v = H e w := by
    rw [← hf v hv w v hw.1 hv.1 ew,← had v w,hs (T v) w,hs v w,
      hf w hw v e hv.1 he (ev.trans ho.symm),hs w e]
  have hp := hf v hv v e hv.1 he (ev.trans ho.symm)
  rw [hvv,ht w hw.1,hs v e,ht v hv.1] at hp
  refine ⟨v,hv.1,?_⟩
  change total (q v) - t * total (q w) < 0 at hn
  linarith only [hp,mul_neg_of_pos_of_neg hc hn]

end BalancedTrace

end ClassicalFPP

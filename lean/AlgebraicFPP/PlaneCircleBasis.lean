import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWeightSeparation

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module

/-- A spanning family of joint eigenvectors with distinct joint
characters is a basis. Commutativity on a larger space is unnecessary. -/
theorem joint_independence {ι κ V : Type} [AddCommGroup V] [Module ℂ V]
    (H : κ → End ℂ V) (w : ι → κ → ℂ) (hw : Function.Injective w)
    (v : ι → V) (hv : ∀ i, v i ≠ 0) (he : ∀ i k, H k (v i) = w i k • v i) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro c hc
    rw [Finset.sum_insert ha] at hc
    have hz (i : ι) (hi : i ∈ s) : c i = 0 := by
      have hne : w i ≠ w a := fun h ↦ ha (hw h ▸ hi)
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
      have hp : ∑ t ∈ s, ((w t k - w a k)*c t) • v t = 0 := by
        have h₁ := congrArg (H k) hc
        have h₂ := congrArg (fun x : V ↦ w a k • x) hc
        simp only [map_add,map_sum,map_smul,he,smul_smul,map_zero] at h₁
        simp only [smul_add,Finset.smul_sum,smul_smul,smul_zero] at h₂
        simp only [sub_mul,sub_smul,Finset.sum_sub_distrib]
        have heq := h₁.trans h₂.symm
        rw [mul_comm (c a)] at heq
        rw [sub_eq_zero,← add_left_cancel heq]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm]
      exact (mul_eq_zero.mp (ih _ hp i hi)).resolve_left (sub_ne_zero.mpr hk)
    rw [Finset.sum_eq_zero (fun i hi ↦ by rw [hz i hi,zero_smul]),add_zero] at hc
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (smul_eq_zero.mp hc).resolve_right (hv i)
    · exact hz i hi

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns

import ClassicalFPP.PositiveResolvent
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Existence of normalized solutions on an invariant subspace. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 1900
namespace ClassicalFPP.PositiveResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (D : Module.End ℝ E) (d : ℝ)
  (S : Submodule ℝ E) (w : E)

/-- A normalized solution on the invariant subspace, with nonnegative
scalar on the right. -/
def Solution (t : ℝ) (f : E) (c : ℝ) : Prop :=
  f ∈ S ∧ 0 ≤ c ∧ pencil D d t f = c • w ∧ ‖(f,c)‖ = 1

theorem normalize (t : ℝ) {f : E} {c : ℝ} (hf : f ∈ S) (hc : 0 ≤ c)
    (he : pencil D d t f = c • w) (hne : (f,c) ≠ (0 : E × ℝ)) :
    ∃ a : ℝ, 0 < a ∧ Solution D d S w t (a • f) (a * c) := by
  let a := ‖(f,c)‖⁻¹
  have hn := norm_pos_iff.mpr hne
  have ha : 0 < a := inv_pos.mpr hn
  refine ⟨a,ha,S.smul_mem a hf,mul_nonneg ha.le hc,?_,?_⟩
  · rw [map_smul,he,smul_smul]
  change ‖a • (f,c)‖ = 1
  rw [norm_smul,Real.norm_of_nonneg ha.le]
  exact inv_mul_cancel₀ hn.ne'

theorem solution_exists (hi : ∀ f ∈ S, D f ∈ S) (hw : w ∈ S) (t : ℝ) :
    ∃ f c, Solution D d S w t f c := by
  have hp : ∀ f ∈ S, pencil D d t f ∈ S := by
    intro f hf
    rw [pencil_apply]
    exact S.sub_mem (S.smul_mem _ hf) (S.smul_mem _ (hi f hf))
  let L := (pencil D d t).restrict hp
  by_cases h : Function.Injective L
  · obtain ⟨f,hf⟩ := LinearMap.injective_iff_surjective.mp h ⟨w,hw⟩
    have he : pencil D d t f.val = (1:ℝ) • w := by
      rw [one_smul]
      exact congrArg Subtype.val hf
    obtain ⟨a,_,ha⟩ := normalize D d S w t f.property zero_le_one he
      (fun h' ↦ one_ne_zero (congrArg Prod.snd h'))
    exact ⟨_,_,ha⟩
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp h
  let f := x - y
  have hf : f.val ≠ 0 := fun hz ↦ hne (sub_eq_zero.mp (Subtype.ext hz : x - y = 0))
  have he : pencil D d t f.val = (0:ℝ) • w := by
    rw [zero_smul]
    have hz : L f = 0 := by rw [show f = x-y from rfl,map_sub,hxy,sub_self]
    exact congrArg Subtype.val hz
  obtain ⟨a,_,ha⟩ := normalize D d S w t f.property le_rfl he
    (fun h' ↦ hf (congrArg Prod.fst h'))
  exact ⟨_,_,ha⟩

end ClassicalFPP.PositiveResolvent

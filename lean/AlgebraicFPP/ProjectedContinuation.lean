import SharedGK.Modules.Basic
import ClassicalFPP.CompactTransition

noncomputable section

open Langlands.RealCoveringGroups Set Filter
open scoped Topology
set_option autoImplicit false

namespace ClassicalFPP.SectionThree

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- An identity of meromorphic functions on the positive real ray can
be checked away from finitely many points. No value at a pole enters
the conclusion. -/
theorem meromorphic_of_regular_ray (E : Finset ℂ) {a b : ℂ → F}
    (ha : MeromorphicOn a univ) (hb : MeromorphicOn b univ)
    (h : ∀ s : ℝ, 0 < s → (s : ℂ) ∉ E → a s = b s) :
    ∀ z : ℂ, a =ᶠ[𝓝[≠] z] b := by
  classical
  induction E using Finset.induction_on generalizing a b with
  | empty =>
    exact meromorphic_eventuallyEq_of_positive_real ha hb (fun s hs ↦ h s hs (by simp))
  | @insert x E hx ih =>
    have hM : MeromorphicOn (fun z : ℂ ↦ z - x) univ :=
      MeromorphicOn.id.sub (MeromorphicOn.const x)
    have ht (s : ℝ) (hs : 0 < s) (hE : (s : ℂ) ∉ E) :
        ((s : ℂ) - x) • a s = ((s : ℂ) - x) • b s := by
      by_cases e : (s : ℂ) = x
      · rw [e, sub_self, zero_smul, zero_smul]
      rw [h s hs (by simp only [Finset.mem_insert, e, hE, or_self, not_false_eq_true])]
    intro z
    have he : ∀ᶠ w in 𝓝[≠] z, w ≠ x := by
      by_cases hz : z = x
      · subst z
        exact self_mem_nhdsWithin
      exact eventually_ne_nhdsWithin hz
    filter_upwards [ih (hM.smul ha) (hM.smul hb) ht z, he] with w hw hne
    exact smul_right_injective F (sub_ne_zero.mpr hne) hw

/-- Meromorphic conclusion of Lemma 3.7, coefficient by coefficient.
It applies after evaluation by any linear functional on the detecting
multiplicity space. The constant κ need not be positive. -/
theorem lemma37_meromorphic (E : Finset ℂ) (κ : ℂ) (v : F) (a : ℂ → F)
    (ha : MeromorphicOn a univ)
    (h : ∀ s : ℝ, 0 < s → (s : ℂ) ∉ E → (s : ℂ) + κ ≠ 0 →
      a s = (((s : ℂ) - κ) / ((s : ℂ) + κ)) • v) :
    (∀ z : ℂ, a =ᶠ[𝓝[≠] z] (fun w ↦ ((w - κ) / (w + κ)) • v)) ∧
    ∀ z : ℂ, ContinuousAt a z → z + κ ≠ 0 → a z = ((z - κ) / (z + κ)) • v := by
  classical
  have hf := meromorphic_of_regular_ray (insert (-κ) E) ha
    (((MeromorphicOn.id.sub (MeromorphicOn.const κ)).div
      (MeromorphicOn.id.add (MeromorphicOn.const κ))).smul (MeromorphicOn.const v))
    (fun s hs he ↦ h s hs (fun hE ↦ he (Finset.mem_insert_of_mem hE))
      (fun hz ↦ he (Finset.mem_insert.mpr (.inl (eq_neg_of_add_eq_zero_left hz)))))
  refine ⟨hf, fun z hz hd ↦ ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (hz.tendsto.mono_left nhdsWithin_le_nhds)
    ((((continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) hd).smul
      continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds) (hf z)

end ClassicalFPP.SectionThree

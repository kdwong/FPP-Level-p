import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Module

/-! Separation of simultaneous weights in an algebraic tensor. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

/-- In a space spanned by simultaneous eigenvectors, a joint weight
space is spanned by the vectors with that weight. Only finitely many
eigenvectors are needed for any one vector. -/
theorem simultaneous_weight {S : Set V} (A : ι → End ℂ V)
    (eig : ∀ v ∈ S, ∀ i, ∃ c : ℂ, A i v = c • v)
    (t : ι → ℂ) (W : Submodule ℂ V)
    (ht : ∀ v ∈ S, (∀ i, A i v = t i • v) → v ∈ W)
    {z : V} (hz : z ∈ Submodule.span ℂ S) (weight : ∀ i, A i z = t i • z) :
    z ∈ W := by
  have proj (T : Finset V) (hs : (T : Set V) ⊆ S) : ∃ P : End ℂ V,
      P z = z ∧ (∀ v ∈ S, ∃ c : ℂ, P v = c • v) ∧ ∀ v ∈ T, P v ∈ W := by
    induction T using Finset.induction_on with
    | empty => exact ⟨LinearMap.id, rfl, fun v _ ↦ ⟨1, (one_smul _ _).symm⟩, by simp⟩
    | @insert v T hv ih =>
      have h := hs (Finset.mem_insert_self v T)
      obtain ⟨P, hp, he, hw⟩ := ih (fun w hh ↦ hs (Finset.mem_insert_of_mem hh))
      by_cases h₀ : ∀ i, A i v = t i • v
      · refine ⟨P, hp, he, fun w h' ↦ ?_⟩
        rcases Finset.mem_insert.mp h' with rfl | ha
        · obtain ⟨c, hc⟩ := he w h
          rw [hc]
          exact W.smul_mem _ (ht _ h h₀)
        exact hw _ ha
      obtain ⟨i, hi⟩ := not_forall.mp h₀
      obtain ⟨c, hc⟩ := eig _ h i
      have hn : t i - c ≠ 0 := sub_ne_zero.mpr (fun eq ↦ hi (eq.symm ▸ hc))
      let Q := (t i - c)⁻¹ • (A i - c • (LinearMap.id : End ℂ V))
      have hq (w : V) (d : ℂ) (hd : A i w = d • w) :
          Q w = ((t i - c)⁻¹ * (d - c)) • w := by
        simp only [Q, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, hd,
          ← sub_smul, smul_smul]
      refine ⟨P.comp Q, ?_, ?_, ?_⟩
      · rw [LinearMap.comp_apply, hq z _ (weight i), inv_mul_cancel₀ hn, one_smul, hp]
      · intro w ha
        obtain ⟨d, hd⟩ := eig w ha i
        obtain ⟨b, hb⟩ := he w ha
        rw [LinearMap.comp_apply, hq _ _ hd, map_smul, hb, smul_smul]
        exact ⟨_, rfl⟩
      intro w hh
      rw [LinearMap.comp_apply]
      rcases Finset.mem_insert.mp hh with rfl | ha
      · rw [hq _ _ hc, sub_self, mul_zero, zero_smul, map_zero]
        exact W.zero_mem
      obtain ⟨d, hd⟩ := eig w (hs hh) i
      rw [hq _ _ hd, map_smul]
      exact W.smul_mem _ (hw w ha)
  obtain ⟨T, hs, hz⟩ := Submodule.mem_span_finite_of_mem_span hz
  obtain ⟨P, hp, _, hw⟩ := proj T hs
  have le : Submodule.span ℂ (T : Set V) ≤ W.comap P := Submodule.span_le.mpr hw
  rw [← hp]
  exact le hz

end ClassicalFPP.SectionSeven

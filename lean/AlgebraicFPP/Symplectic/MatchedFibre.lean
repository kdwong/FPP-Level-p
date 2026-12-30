import SharedGK.Modules.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Multiset.MapFold

/-! Assembly of the permutations on the separate content fibres. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.PolarRestriction

theorem same_fibre_permutation {I A : Type} [Fintype I] (c : I → ℝ)
    (u v : I → A)
    (h : ∀ x : ℝ, ∀ (n : ℕ) [Nonempty (Fin n)],
      ∀ e : Fin n ≃ {i // c i = x}, ∃ σ : Equiv.Perm (Fin n),
        ∀ i, u (e (σ i)).val = v (e i).val) :
    ∃ σ : Equiv.Perm I, (∀ i, c (σ i) = c i) ∧ ∀ i, u (σ i) = v i := by
  have h₀ (x : ℝ) : ∃ τ : Equiv.Perm {i // c i = x},
      ∀ i : {i // c i = x}, u (τ i).val = v i.val := by
    let J := {i // c i = x}
    let n := Fintype.card J
    let e : Fin n ≃ J := (Fintype.equivFin J).symm
    by_cases hn : Nonempty (Fin n)
    · letI : Nonempty (Fin n) := hn
      obtain ⟨σ,hσ⟩ := h x n e
      refine ⟨(e.symm.trans σ).trans e,fun i ↦ ?_⟩
      simpa only [Equiv.trans_apply,e.apply_symm_apply] using hσ (e.symm i)
    · exact ⟨Equiv.refl _,fun i ↦ (hn ⟨e.symm i⟩).elim⟩
  let τ := fun x ↦ (h₀ x).choose
  let e := Equiv.sigmaFiberEquiv c
  let σ := e.symm.trans ((Equiv.sigmaCongrRight τ).trans e)
  exact ⟨σ,fun i ↦ (τ (c i) ⟨i,rfl⟩).property,fun i ↦ (h₀ (c i)).choose_spec ⟨i,rfl⟩⟩

/-- A Weyl permutation on each fibre preserves all joint multiplicities.
The values of the two functions may lie in an arbitrary common type. -/
theorem same_fibre_labels {I A T : Type} [Fintype I] (c : I → ℝ)
    (u v : I → A) (F : ℝ → A → T)
    (h : ∀ x : ℝ, ∀ (n : ℕ) [Nonempty (Fin n)],
      ∀ e : Fin n ≃ {i // c i = x}, ∃ σ : Equiv.Perm (Fin n),
        ∀ i, u (e (σ i)).val = v (e i).val) :
    Finset.univ.val.map (fun i ↦ F (c i) (u i)) =
    Finset.univ.val.map (fun i ↦ F (c i) (v i)) := by
  obtain ⟨σ,hc,hu⟩ := same_fibre_permutation c u v h
  have hm : (fun i ↦ F (c i) (u i)) ∘ σ = (fun i ↦ F (c i) (v i)) := by
    funext i
    simp only [Function.comp_apply,hc,hu]
  rw [← hm,← Multiset.map_map,Multiset.map_univ_val_equiv]

end ClassicalFPP.PolarRestriction

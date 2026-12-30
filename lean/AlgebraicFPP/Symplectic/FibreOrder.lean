import SharedGK.Modules.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic

/-! Matching two regular orders separately on each fibre. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 440000

namespace ClassicalFPP.PolarRestriction.Fibre

private theorem enumerate_increasing {I : Type} [Fintype I] (v : I → ℝ)
    (hv : Function.Injective v) :
    ∃ e : Fin (Fintype.card I) ≃ I, StrictMono (fun i ↦ v (e i)) := by
  let a := (Fintype.equivFin I).symm
  let s := Tuple.sort (v ∘ a)
  refine ⟨s.trans a,fun i j hij ↦ ?_⟩
  have h : v (a (s i)) ≤ v (a (s j)) := Tuple.monotone_sort (v ∘ a) hij.le
  exact h.lt_of_ne (fun e ↦ hij.ne (s.injective (a.injective (hv e))))

private theorem match_increasing {I : Type} [Fintype I] (v z : I → ℝ)
    (hv : Function.Injective v) (hz : Function.Injective z) :
    ∃ σ : Equiv.Perm I, ∀ i j, (v i < v j ↔ z (σ i) < z (σ j)) := by
  obtain ⟨a,ha⟩ := enumerate_increasing v hv
  obtain ⟨b,hb⟩ := enumerate_increasing z hz
  refine ⟨a.symm.trans b,fun i j ↦ ?_⟩
  have he : v (a (a.symm i)) < v (a (a.symm j)) ↔
      z (b (a.symm i)) < z (b (a.symm j)) := ha.lt_iff_lt.trans hb.lt_iff_lt.symm
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using he

theorem match_order {I : Type} [Fintype I] (w v z : I → ℝ)
    (hv : Function.Injective v) (hz : Function.Injective z) :
    ∃ σ : Equiv.Perm I, (∀ i, w (σ i) = w i) ∧
      ∀ i j, w i = w j → (v i < v j ↔ z (σ i) < z (σ j)) := by
  have h (x : ℝ) : ∃ τ : Equiv.Perm {i // w i = x},
      ∀ i j : {i // w i = x}, v i.val < v j.val ↔ z (τ i).val < z (τ j).val :=
    match_increasing _ _ (hv.comp Subtype.val_injective) (hz.comp Subtype.val_injective)
  let τ := fun x ↦ (h x).choose
  have hτ := fun x ↦ (h x).choose_spec
  let e := Equiv.sigmaFiberEquiv w
  let σ := e.symm.trans ((Equiv.sigmaCongrRight τ).trans e)
  have hσ (x : ℝ) (i : {i // w i = x}) : σ i.val = (τ x i).val := by
    obtain ⟨i,rfl⟩ := i
    rfl
  refine ⟨σ,fun i ↦ (τ (w i) ⟨i,rfl⟩).property,fun i j hij ↦ ?_⟩
  have hi : σ i = (τ (w j) ⟨i,hij⟩).val := hσ _ ⟨i,hij⟩
  have hj : σ j = (τ (w j) ⟨j,rfl⟩).val := hσ _ ⟨j,rfl⟩
  rw [hi,hj]
  exact hτ _ ⟨i,hij⟩ ⟨j,rfl⟩

end ClassicalFPP.PolarRestriction.Fibre

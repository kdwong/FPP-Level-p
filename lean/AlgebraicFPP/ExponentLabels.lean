import SharedGK.Modules.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Embedding.Basic

/-! Assignment of nonnegative real exponents to a prescribed multiset of labels. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionSix

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A family with no larger multiplicity at any label admits an injection
preserving the label. -/
theorem embed_by_multiplicity {L : Type*} [DecidableEq L] (c : J → L) (b : I → L)
    (h : ∀ z, (∑ j, if c j = z then (1 : ℕ) else 0) ≤
      ∑ i, if b i = z then (1 : ℕ) else 0) :
    ∃ e : J ↪ I, ∀ j, b (e j) = c j := by
  have hm (z : L) : Fintype.card {j // c j = z} ≤ Fintype.card {i // b i = z} := by
    simpa [Fintype.card_subtype, Finset.sum_boole] using h z
  let m (z : L) : {j // c j = z} ↪ {i // b i = z} :=
    (Function.Embedding.nonempty_of_card_le (hm z)).some
  let t : (Σ z, {j // c j = z}) ↪ (Σ z, {i // b i = z}) :=
    Function.Embedding.sigmaMap (β := fun z ↦ {j // c j = z})
      (β' := fun z ↦ {i // b i = z}) (Function.Embedding.refl L) m
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.toEmbedding.trans
    (t.trans (Equiv.sigmaFiberEquiv b).toEmbedding), fun j ↦ ?_⟩
  exact (m (c j) ⟨j, rfl⟩).property

private theorem subtype_sum (p : J → Prop) [DecidablePred p] (g : J → ℕ) :
    (∑ j : {j // p j}, g j.val) = ∑ j, if p j then g j else 0 := by
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro j hj
    exact if_neg (fun h ↦ hj ⟨⟨j,h⟩,rfl⟩)
  · intro j
    exact (if_pos j.property).symm

/-- Place the given exponents at their respective labels, filling every
unused position with zero. This statement allows repeated exponents. -/
theorem assign_exponents (c u : J → ℝ) (p : J → Prop) [DecidablePred p]
    (hu : ∀ j, p j → 0 ≤ u j) (b : I → ℝ)
    (h : ∀ z, (∑ j, if p j then (if c j = z then (1 : ℕ) else 0) else 0) ≤
      ∑ i, if b i = z then (1 : ℕ) else 0) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ F : ℝ → ℝ → ℕ, (∀ r, F r 0 = 0) →
      (∑ i, F (b i) (y i)) = ∑ j, if p j then F (c j) (u j) else 0 := by
  obtain ⟨e, he⟩ := embed_by_multiplicity (fun j : {j // p j} ↦ c j.val) b
    (fun z ↦ (subtype_sum p (fun j ↦ if c j = z then 1 else 0)).le.trans (h z))
  let t : {j // p j} → ℝ := fun j ↦ u j.val
  let y := Function.extend e t (fun _ ↦ 0)
  have h₀ (i : I) (hi : i ∉ Set.range e) : y i = 0 := Function.extend_apply' _ _ _ hi
  have h₁ (j : {j // p j}) : y (e j) = u j.val := e.injective.extend_apply _ _ _
  refine ⟨y, ?_, fun F hF ↦ ?_⟩
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      rw [h₁]
      exact hu _ j.property
    exact (h₀ i hi).ge
  · rw [← subtype_sum p (fun j ↦ F (c j) (u j))]
    symm
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro i hi
      rw [h₀ i hi, hF]
    · intro j
      rw [he, h₁]

end ClassicalFPP.SectionSix

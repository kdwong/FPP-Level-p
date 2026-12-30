import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.Complex.Basic

noncomputable section

open Module Set.powersetCard
open scoped TensorProduct BigOperators

namespace ClassicalFPP

/-- The exterior coefficient indexed by the two monomials obtained by
inserting a fixed omitted moving axis is nonzero. -/
theorem splitSymplectic_sign_witness_coordinate_ne_zero
    {I V : Type*} [LinearOrder I] [AddCommGroup V] [Module ℂ V]
    (b : Basis I ℂ V) (S T E : Finset I)
    (j : I) (hj : j ∈ E) (hjS : j ∉ S) (hjT : j ∉ T) :
    (b.ExteriorAlgebra.tensorProduct b.ExteriorAlgebra).coord (insert j S, insert j T)
      (∑ i ∈ E, (2 : ℂ) •
        ((b.ExteriorAlgebra {i} * b.ExteriorAlgebra S) ⊗ₜ[ℂ]
          (b.ExteriorAlgebra {i} * b.ExteriorAlgebra T))) ≠ 0 := by
  let B := b.ExteriorAlgebra.tensorProduct b.ExteriorAlgebra
  let f (i : I) := (2 : ℂ) • ((b.ExteriorAlgebra {i} * b.ExteriorAlgebra S) ⊗ₜ[ℂ]
    (b.ExteriorAlgebra {i} * b.ExteriorAlgebra T))
  have hf (i : I) (hiS : i ∉ S) (hiT : i ∉ T) :
      f i = (2 : ℂ) • B (insert i S, insert i T) ∨
      f i = (-2 : ℂ) • B (insert i S, insert i T) := by
    let u : Set.powersetCard I 1 := ⟨{i}, by simp⟩
    let s : Set.powersetCard I S.card := ⟨S, rfl⟩
    let t : Set.powersetCard I T.card := ⟨T, rfl⟩
    have hs : Disjoint u.val s.val :=
      Finset.disjoint_singleton_left.mpr hiS
    have ht : Disjoint u.val t.val :=
      Finset.disjoint_singleton_left.mpr hiT
    have hsu : (disjUnion hs).val = insert i S := by
      change Finset.disjUnion {i} S hs = _
      rw [Finset.disjUnion_eq_union, Finset.singleton_union]
    have htu : (disjUnion ht).val = insert i T := by
      change Finset.disjUnion {i} T ht = _
      rw [Finset.disjUnion_eq_union, Finset.singleton_union]
    change (2 : ℂ) • ((b.ExteriorAlgebra u * b.ExteriorAlgebra s) ⊗ₜ[ℂ]
      (b.ExteriorAlgebra u * b.ExteriorAlgebra t)) = _ ∨
      (2 : ℂ) • ((b.ExteriorAlgebra u * b.ExteriorAlgebra s) ⊗ₜ[ℂ]
        (b.ExteriorAlgebra u * b.ExteriorAlgebra t)) = _
    rw [ExteriorAlgebra.basis_mul_of_disjoint b u s hs,
      ExteriorAlgebra.basis_mul_of_disjoint b u t ht, hsu, htu]
    rcases Int.units_eq_one_or (permOfDisjoint hs).sign with h₁ | h₁ <;>
      rcases Int.units_eq_one_or (permOfDisjoint ht).sign with h₂ | h₂ <;>
      simp [B, Basis.tensorProduct_apply', h₁, h₂, TensorProduct.neg_tmul, TensorProduct.tmul_neg, smul_neg]
  let P := B.coord (insert j S, insert j T)
  have hP : P (f j) ≠ 0 := by
    rcases hf j hjS hjT with h | h <;> simp [h, P, Basis.coord_apply]
  have hvan (i : I) (D : Finset I) (hi : i ∈ D) :
      b.ExteriorAlgebra {i} * b.ExteriorAlgebra D = 0 :=
    ExteriorAlgebra.basis_mul_of_not_disjoint b
      (⟨{i}, by simp⟩ : Set.powersetCard I 1) (⟨D, rfl⟩ : Set.powersetCard I D.card)
      (fun h ↦ Finset.disjoint_left.mp h (Finset.mem_singleton_self i) hi)
  have hzero (i : I) (_ : i ∈ E) (hij : i ≠ j) : P (f i) = 0 := by
    by_cases hiS : i ∈ S
    · simp [f, hvan i S hiS]
    by_cases hiT : i ∈ T
    · simp [f, hvan i T hiT]
    have he : (insert i S, insert i T) ≠ (insert j S, insert j T) := by
      intro h
      have h' : insert i S = insert j S := congrArg Prod.fst h
      have hmem : i ∈ insert j S := by rw [← h']; exact Finset.mem_insert_self i S
      exact (Finset.mem_insert.mp hmem).elim hij hiS
    rcases hf i hiS hiT with h | h <;> simp [h, P, Basis.coord_apply, Ne.symm he]
  change P (∑ i ∈ E, f i) ≠ 0
  calc
    P (∑ i ∈ E, f i) = ∑ i ∈ E, P (f i) := map_sum P f E
    _ = P (f j) := Finset.sum_eq_single j hzero (fun h ↦ (h hj).elim)
    _ ≠ 0 := hP

/-- Wedge multiplication on both factors gives a nonzero sum when at least
one moving sign line is disjoint from both initial exterior monomials. -/
theorem splitSymplectic_sign_witness_ne_zero
    {I V : Type*} [LinearOrder I] [AddCommGroup V] [Module ℂ V]
    (b : Basis I ℂ V) (S T E : Finset I)
    (hE : ∃ i ∈ E, i ∉ S ∧ i ∉ T) :
    (∑ i ∈ E, (2 : ℂ) •
      ((b.ExteriorAlgebra {i} * b.ExteriorAlgebra S) ⊗ₜ[ℂ]
        (b.ExteriorAlgebra {i} * b.ExteriorAlgebra T))) ≠ 0 := by
  obtain ⟨j, hj, hjS, hjT⟩ := hE
  have h := splitSymplectic_sign_witness_coordinate_ne_zero b S T E j hj hjS hjT
  intro hz
  exact h (hz ▸ map_zero _)


/-- The plane weights, the degree of the second monomial and the line
parities determine the two exterior monomials in the sign-character fibre. -/
theorem splitSymplectic_sign_monomials_unique
    {I : Type*} [DecidableEq I]
    (P L L₀ S T : Finset I) (neg : I → I)
    (hcover : ∀ i, i ∈ P ∨ i ∈ P.image neg ∨ i ∈ L)
    (hdis : Disjoint P L) (hL₀ : L₀ ⊆ L) (hdegree : T.card = P.card)
    (hplane : ∀ i ∈ P, (if i ∈ S then (1 : ℤ) else 0) + (if i ∈ T then 1 else 0) -
      (if neg i ∈ S then 1 else 0) - (if neg i ∈ T then 1 else 0) = 2)
    (hline : ∀ i ∈ L, ((if i ∈ S then (1 : ℕ) else 0) + (if i ∈ T then 1 else 0)) % 2 =
      if i ∈ L₀ then 1 else 0) :
    S = P ∪ L₀ ∧ T = P := by
  have hp (i : I) (hi : i ∈ P) : i ∈ S ∧ i ∈ T ∧ neg i ∉ S := by
    have h := hplane i hi
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
      by_cases hNS : neg i ∈ S <;> by_cases hNT : neg i ∈ T <;>
      norm_num [hS, hT, hNS, hNT] at h <;> simp_all
  have hT : T = P :=
    (Finset.eq_of_subset_of_card_le (fun i hi ↦ (hp i hi).2.1) hdegree.le).symm
  have hl (i : I) (hi : i ∈ L) : i ∈ S ↔ i ∈ L₀ := by
    have hnot : i ∉ T := by rw [hT]; exact fun hp ↦ Finset.disjoint_left.mp hdis hp hi
    have h := hline i hi
    by_cases hS : i ∈ S <;> by_cases h₀ : i ∈ L₀ <;> norm_num [hS, h₀, hnot] at h <;> simp_all
  refine ⟨?_, hT⟩
  ext i
  simp only [Finset.mem_union]
  constructor
  · intro hi
    rcases hcover i with h | h | h
    · exact Or.inl h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      exact ((hp j hj).2.2 hi).elim
    · exact Or.inr ((hl i h).mp hi)
  · rintro (h | h)
    · exact (hp i h).1
    · exact (hl i (hL₀ h)).mpr h
end ClassicalFPP

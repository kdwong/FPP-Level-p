import AlgebraicFPP.SpinRetainedIndex
import AlgebraicFPP.RestrictDifferences
import ClassicalFPP.SectionSixExponentMultiplicity

/-! Recovering the plane parameters of Lemma 7.3 from the fine spectrum. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionSeven.Cut

variable {a b : ℕ} {α : Weight a} {β : Weight b} (C : Cut α β)

local notation "r" => rank α β
local notation "m" => multiplicity α β
local notation "c" => contents α β 0 1
local notation "ι" => {i // Retained α β i}
local notation "d" => fun i ↦ centre (C.degree i)

include C in
theorem nonzero_content (j : FullIndex a b 0 1) : (c) j ≠ 0 := by
  rcases j with (j | j) | ⟨j,_⟩
  · exact (C.positive j).ne'
  · intro h
    have hm := ((spin_zero_iff (ε := 1) (δ := 0) C.odd C.even (by decide) j).mp h).2
    rw [C.no_half] at hm
    omega
  exact Fin.elim0 j

private theorem plane_multiplicity (z : ℝ) :
    (∑ j : (ι), if (c) j.val = z then (1 : ℕ) else 0) ≤
      2 * (∑ i, if (d) i = z then (1 : ℕ) else 0) + 1 := by
  rw [C.retained_contents_sum (fun x ↦ if x = z then 1 else 0), two_mul]
  apply Nat.add_le_add_left
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  have he := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel he))

/-- The plane exponents, including their zero values, are determined up
to permutations at equal degree. No choice of ordered coordinates in an
equal-content block is required. -/
theorem parameters_of_symmetry (v : FullIndex a b 0 1 → ℝ)
    (hs : SymmetricDifferences (c) (fun i ↦ v i - (c) i)) :
    ∃ x, Parameters C v x := by
  let b₀ : (ι) → ℝ := fun j ↦ (c) j.val
  let t : (ι) → ℝ := fun j ↦ v j.val - (c) j.val
  have h : SymmetricDifferences b₀ t := by
    apply hs.restrict (Function.Embedding.subtype (Retained α β))
    intro i j he
    obtain ⟨B,hB,hc⟩ := i.property
    exact ⟨⟨j, B,hB,he.trans hc⟩,rfl⟩
  obtain ⟨x,hx,hval⟩ := h.planes (d) (fun z _ ↦ C.plane_multiplicity z)
  let b₁ : PlaneIndex (r) (m) → ℝ :=
    Sum.elim (Sum.elim (d) (d)) (fun j ↦ j.val + (1 : ℝ))
  let w : PlaneIndex (r) (m) → ℝ := Sum.elim (Sum.elim x (-x)) (fun _ ↦ 0)
  have hc (f : ℝ → ℕ) : (∑ i, f (b₁ i)) = ∑ j, f (b₀ j) := by
    simp only [b₁,b₀,PlaneIndex,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      C.retained_contents_sum]
  have ht (f : ℝ → ℝ → ℕ) (hf : ∀ z, f z 0 = 0) :
      (∑ i, f (b₁ i) (w i)) = ∑ j, f (b₀ j) (t j) := by
    have hn (j : (ι)) : b₀ j ≠ 0 := C.nonzero_content j.val
    simp only [b₁,w,PlaneIndex,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Pi.neg_apply,hf,Finset.sum_const_zero,add_zero]
    simpa only [b₁,w,PlaneIndex,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Pi.neg_apply, hf, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, hn, if_false]
      using hval f hf
  obtain ⟨e,he⟩ := match_exponents b₁ w b₀ t hc ht
  refine ⟨x,hx,e, fun i ↦ ?_⟩
  obtain ⟨hc',ht'⟩ := he i
  have eq : v (e i) = b₁ i + w i := by
    change v (e i) - b₀ (e i) = w i at ht'
    rw [hc'] at ht'
    exact sub_eq_iff_eq_add'.mp ht'
  change (b₀ (e i),v (e i)) = _
  rw [hc', eq]
  rcases i with (i | i) | i <;>
    simp only [planeParameter,b₁,w,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
      sub_eq_add_neg,add_zero]

end ClassicalFPP.SectionSeven.Cut

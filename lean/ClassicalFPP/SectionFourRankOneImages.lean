import ClassicalFPP.SectionFourRankOneNormalized
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! Irreducible images of the rank-one operators and the limits at zero. -/

noncomputable section
open Finsupp
set_option autoImplicit false
namespace ClassicalFPP.SectionFour.RankOne

local notation "V" => (ℤ →₀ ℂ)
local notation "e" => rankOneCompactWeightVector
local notation "H" => rankOneCompactCartan
local notation "E" => rankOneCompactRaise
local notation "F" => rankOneCompactLower

/-- Stability under the compact Cartan element and the two root operators
of the rank-one Lie algebra. -/
structure Stable (a : ℤ) (z : ℂ) (S : Submodule ℂ V) : Prop where
  cartan : ∀ x ∈ S, H a x ∈ S
  raise : ∀ x ∈ S, E a z x ∈ S
  lower : ∀ x ∈ S, F a z x ∈ S

/-- A nonzero invariant subspace without a proper nonzero invariant subspace. -/
def Simple (a : ℤ) (z : ℂ) (S : Submodule ℂ V) : Prop :=
  Stable a z S ∧ S ≠ ⊥ ∧ ∀ T ≤ S, Stable a z T → T ≠ ⊥ → T = S

private theorem cartan_apply (a r : ℤ) (x : V) :
    H a x r = ((a + 2 * r : ℤ) : ℂ) * x r := by
  let p : V →ₗ[ℂ] ℂ := Finsupp.lapply r
  have h : p.comp (H a) = ((a + 2 * r : ℤ) : ℂ) • p := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    change (H a (e i)) r = ((a + 2 * r : ℤ) : ℂ) * e i r
    rw [rankOneCompactCartan_weightVector, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : i = r
    · rw [h]
    · simp [rankOneCompactWeightVector, h]
  exact LinearMap.congr_fun h x

/-- A stable subspace contains each weight occurring in one of its vectors. -/
theorem Stable.weight_mem {a : ℤ} {z : ℂ} {S : Submodule ℂ V} (h : Stable a z S)
    (x : V) (hx : x ∈ S) (r : ℤ) (hr : x r ≠ 0) : e r ∈ S := by
  by_cases hn : ∃ s, x s ≠ 0 ∧ s ≠ r
  · obtain ⟨s, hs, hsr⟩ := hn
    let y := H a x - ((a + 2 * s : ℤ) : ℂ) • x
    have hy : y ∈ S := S.sub_mem (h.cartan x hx) (S.smul_mem _ hx)
    have val (t : ℤ) : y t = (2 * ((t : ℂ) - s)) * x t := by
      simp only [y, Finsupp.sub_apply, cartan_apply, Finsupp.smul_apply, smul_eq_mul]
      push_cast
      ring
    have hsmall : y.support ⊂ x.support := by
      refine ⟨fun t ht ↦ Finsupp.mem_support_iff.mpr (fun he ↦ ?_), fun hn ↦ ?_⟩
      · exact Finsupp.mem_support_iff.mp ht (by rw [val, he, mul_zero])
      · exact Finsupp.mem_support_iff.mp (hn (Finsupp.mem_support_iff.mpr hs)) (by simp [val])
    have hne : y r ≠ 0 := by
      rw [val]
      exact mul_ne_zero (mul_ne_zero (by norm_num)
        (sub_ne_zero.mpr (Int.cast_injective.ne hsr.symm))) hr
    exact h.weight_mem y hy r hne
  · have hval : x = x r • e r := by
      ext t
      by_cases ht : t = r
      · simp [ht, rankOneCompactWeightVector]
      · have hz : x t = 0 := Classical.byContradiction fun hz ↦ hn ⟨t, hz, ht⟩
        simp [hz, rankOneCompactWeightVector, Ne.symm ht]
    have hh := S.smul_mem (x r)⁻¹ (hval ▸ hx : x r • e r ∈ S)
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at hh
termination_by x.support.card
decreasing_by exact Finset.card_lt_card hsmall

theorem Stable.exists_weight {a : ℤ} {z : ℂ} {S : Submodule ℂ V} (h : Stable a z S)
    (hne : S ≠ ⊥) : ∃ r, e r ∈ S := by
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨r, hr⟩ := Function.ne_iff.mp (show (x : ℤ → ℂ) ≠ (0 : ℤ → ℂ) from
    fun he ↦ hn (Finsupp.ext (congrFun he)))
  exact ⟨r, h.weight_mem x hx r hr⟩

private theorem step_up {a : ℤ} {z : ℝ} {S : Submodule ℂ V} (h : Stable a z S)
    (r : ℤ) (hr : e r ∈ S) (hp : z + ((a + 2 * r : ℤ) : ℝ) + 1 ≠ 0) : e (r + 1) ∈ S := by
  have hc : ((z : ℂ) + ((a + 2 * r : ℤ) : ℂ) + 1) / 2 ≠ 0 :=
    div_ne_zero (by exact_mod_cast hp) (by norm_num)
  have he := h.raise _ hr
  rw [rankOneCompactRaise_weightVector] at he
  exact (S.smul_mem_iff hc).mp he

private theorem prev {a : ℤ} {z : ℝ} {S : Submodule ℂ V} (h : Stable a z S)
    (r : ℤ) (hr : e r ∈ S) (hp : z - ((a + 2 * r : ℤ) : ℝ) + 1 ≠ 0) : e (r - 1) ∈ S := by
  have hc : ((z : ℂ) - ((a + 2 * r : ℤ) : ℂ) + 1) / 2 ≠ 0 :=
    div_ne_zero (by exact_mod_cast hp) (by norm_num)
  have he := h.lower _ hr
  rw [rankOneCompactLower_weightVector] at he
  exact (S.smul_mem_iff hc).mp he

private theorem all_weights {S : Submodule ℂ V} (h : ∀ r, e r ∈ S) : S = ⊤ := by
  apply top_unique
  rw [← Finsupp.supported_univ (α := ℤ) (R := ℂ) (M := ℂ), Finsupp.supported_eq_span_single]
  exact Submodule.span_le.mpr (by rintro _ ⟨r, _, rfl⟩; exact h r)

/-- The lowest weight generates the positive standard module, including
the even series at parameter zero. -/
theorem cyclic {a : ℤ} (ha : 0 ≤ a ∧ a ≤ 1) {u : ℝ} (hu : 0 ≤ u)
    (hp : a = 0 ∨ 0 < u) {S : Submodule ℂ V} (h : Stable a u S)
    (h₀ : e 0 ∈ S) : S = ⊤ := by
  apply all_weights
  intro r
  refine r.inductionOn' 0 h₀ ?_ ?_
  · intro i hi ih
    apply step_up h i ih
    push_cast
    have ht : (0 : ℝ) ≤ i := by exact_mod_cast hi
    have ht' : (0 : ℝ) ≤ a := by exact_mod_cast ha.1
    linarith
  · intro i hi ih
    apply prev h i ih
    push_cast
    have ht : (i : ℝ) ≤ 0 := by exact_mod_cast hi
    have ht' : (a : ℝ) ≤ 1 := by exact_mod_cast ha.2
    rcases hp with rfl | hp <;> norm_num <;> linarith

/-- Every nonzero submodule of the opposite standard module meets the
normalizing line. -/
theorem contains_normalizing_weight {a : ℤ} (ha : 0 ≤ a ∧ a ≤ 1) {u : ℝ} (hu : 0 ≤ u)
    (hp : a = 0 ∨ 0 < u) {S : Submodule ℂ V} (h : Stable a ((-u : ℝ) : ℂ) S)
    (hne : S ≠ ⊥) : e 0 ∈ S := by
  obtain ⟨r, hr⟩ := h.exists_weight hne
  revert hr
  refine r.inductionOn' 0 (fun t ↦ t) ?_ ?_
  · intro i hi ih ht
    apply ih
    have h' := prev h (i + 1) ht
    simp only [add_sub_cancel_right] at h'
    apply h'
    push_cast
    have hi' : (0 : ℝ) ≤ i := by exact_mod_cast hi
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha.1
    linarith
  · intro i hi ih ht
    apply ih
    have h' := step_up h (i - 1) ht
    rw [sub_add_cancel] at h'
    apply h'
    push_cast
    have hi' : (i : ℝ) ≤ 0 := by exact_mod_cast hi
    have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha.2
    rcases hp with rfl | hp <;> norm_num <;> linarith

private theorem basis_ne (r : ℤ) : e r ≠ 0 := by
  intro h
  have h' := congrArg rankOneCompactEvaluation h
  simp at h'

theorem image_simple (a : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) (u : ℝ) (hu : 0 ≤ u)
    (hp : a = 0 ∨ 0 < u) : Simple a (-(u : ℂ)) (operator a u).range := by
  let A := operator a u
  obtain ⟨he, hf, hh⟩ := intertwines a ha (z := (u : ℂ)) hu
  have h₀ : e 0 ∈ A.range := ⟨e 0, normalized _ _⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨H a v, LinearMap.congr_fun hh v⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨E a u v, LinearMap.congr_fun he v⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨F a u v, LinearMap.congr_fun hf v⟩
  · intro h
    change A.range = ⊥ at h
    rw [h] at h₀
    exact basis_ne 0 h₀
  · intro T hT ht hn
    have hz : e 0 ∈ T := contains_normalizing_weight ha hu hp (by rw [Complex.ofReal_neg]; exact ht) hn
    have hs : Stable a u (T.comap A) :=
      ⟨fun x hx ↦ (show A (H a x) ∈ T from
        (show A (H a x) = H a (A x) from LinearMap.congr_fun hh x).symm ▸ ht.cartan (A x) hx),
      fun x hx ↦ (show A (E a u x) ∈ T from
        (show A (E a u x) = E a (-(u : ℂ)) (A x) from LinearMap.congr_fun he x).symm ▸ ht.raise (A x) hx),
      fun x hx ↦ (show A (F a u x) ∈ T from
        (show A (F a u x) = F a (-(u : ℂ)) (A x) from LinearMap.congr_fun hf x).symm ▸ ht.lower (A x) hx)⟩
    have hall := cyclic ha hu hp hs (show A (e 0) ∈ T from (normalized a u).symm ▸ hz)
    refine le_antisymm hT ?_
    rintro _ ⟨x, rfl⟩
    exact (show x ∈ T.comap A from hall.symm ▸ Submodule.mem_top)

theorem even_simple : Simple 0 0 ⊤ := by
  have h := image_simple 0 (by decide) 0 le_rfl (Or.inl rfl)
  have hid : operator 0 0 = LinearMap.id := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    exact even_at_zero i
  simpa [hid] using h

private theorem preserve_supported {D : V →ₗ[ℂ] V} {s : Set ℤ}
    (h : ∀ r ∈ s, D (e r) ∈ supported ℂ ℂ s) :
    ∀ x ∈ supported ℂ ℂ s, D x ∈ supported ℂ ℂ s := by
  have hl : supported ℂ ℂ s ≤ (supported ℂ ℂ s).comap D := by
    nth_rw 1 [supported_eq_span_single]
    exact Submodule.span_le.mpr (by rintro _ ⟨r, hr, rfl⟩; exact h r hr)
  exact fun _ hx ↦ hl hx

/-- Odd series at zero, restricted to the weights of one sign. -/
private theorem half_simple (s : Set ℤ) (hs : s.Nonempty)
    (hside : ∀ r ∈ s, ∀ t, t ∈ s ↔ (0 ≤ t ↔ 0 ≤ r)) :
    Simple 1 0 (supported ℂ ℂ s) := by
  let S := supported ℂ ℂ s
  have hm {r : ℤ} (hr : r ∈ s) : e r ∈ S := single_mem_supported ℂ _ hr
  refine ⟨⟨preserve_supported ?_, preserve_supported ?_, preserve_supported ?_⟩, ?_, ?_⟩
  · intro r hr
    rw [rankOneCompactCartan_weightVector]
    exact S.smul_mem _ (hm hr)
  · intro r hr
    rw [rankOneCompactRaise_weightVector]
    by_cases he : r = -1
    · subst r
      norm_num
    · exact S.smul_mem _ (hm ((hside r hr _).mpr (by omega)))
  · intro r hr
    rw [rankOneCompactLower_weightVector]
    by_cases he : r = 0
    · subst r
      norm_num
    · exact S.smul_mem _ (hm ((hside r hr _).mpr (by omega)))
  · obtain ⟨r, hr⟩ := hs
    intro he
    have hz := hm hr
    change e r ∈ supported ℂ ℂ s at hz
    rw [he] at hz
    exact basis_ne r hz
  · intro T ht h hn
    obtain ⟨r, hr⟩ := h.exists_weight hn
    have hrs : r ∈ s := by
      have hr' := ht hr
      rw [supported_eq_span_single] at hr'
      exact (single_mem_span_single ℂ).mp hr'
    have hc : Stable 1 ((0 : ℝ) : ℂ) T := by simpa using h
    refine le_antisymm ht ?_
    rw [supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change e i ∈ T
    revert hi
    refine i.inductionOn' r (fun _ ↦ hr) ?_ ?_
    · intro j hj ih hh
      have hk := (hside r hrs _).mp hh
      apply step_up hc j (ih ((hside r hrs _).mpr (by omega)))
      have hj' : (j : ℝ) ≠ -1 := by exact_mod_cast (show j ≠ -1 by omega)
      push_cast
      intro he
      apply hj'
      linarith
    · intro j hj ih hh
      have hk := (hside r hrs _).mp hh
      apply prev hc j (ih ((hside r hrs _).mpr (by omega)))
      have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
      push_cast
      intro he
      apply hj'
      linarith

/-- At zero the two irreducible summands of the odd principal series
are the positive and negative compact weights. -/
theorem odd_decomposition :
    let P := supported ℂ ℂ (Set.Ici (0 : ℤ))
    let N := supported ℂ ℂ (Set.Iio (0 : ℤ))
    IsCompl P N ∧ Simple 1 0 P ∧ Simple 1 0 N := by
  have hp : IsCompl (Set.Ici (0 : ℤ)) (Set.Iio 0) := by
    rw [← Set.compl_Ici]
    exact isCompl_compl
  exact ⟨⟨disjoint_supported_supported hp.disjoint, codisjoint_supported_supported hp.codisjoint⟩,
    half_simple _ ⟨0, by simp⟩ (by simp; intros; omega),
    half_simple _ ⟨-1, by simp⟩ (by simp; intros; omega)⟩

end ClassicalFPP.SectionFour.RankOne


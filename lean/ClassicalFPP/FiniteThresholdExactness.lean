import ClassicalFPP.FilteredExactness
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic

noncomputable section

namespace ClassicalFPP

/-- Exactness follows by correcting a cycle at each of the finitely many
real degrees in its filtration, in increasing order. -/
theorem exact_of_finite_thresholdFiltration
    {k A B C : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (levels : Finset ℝ) (F : Finset ℝ → Submodule k B)
    (hF : F levels = ⊤) (h₀ : F ∅ = ⊥)
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (hgf : g.comp f = 0)
    (hstep : ∀ s ∈ levels, ∀ x : B, x ∈ F (levels.filter (fun t ↦ s ≤ t)) → g x = 0 →
      ∃ y : A, x - f y ∈ F (levels.filter (fun t ↦ s < t))) :
    Function.Exact f g := by
  classical
  have hex (J : Finset ℝ)
      (hJ : J = levels ∨ ∃ s : ℝ, J = levels.filter (fun t ↦ s < t))
      (x : B) (hx : x ∈ F J) (hz : g x = 0) : ∃ y, f y = x := by
    induction h : J.card using Nat.strong_induction_on generalizing J x with
    | h n ih =>
      by_cases hJn : J.Nonempty
      · let s := J.min' hJn
        have hs : s ∈ J := Finset.min'_mem J hJn
        have hs' : s ∈ levels := by
          rcases hJ with rfl | ⟨r, hr⟩
          · exact hs
          · rw [hr] at hs
            exact (Finset.mem_filter.mp hs).1
        have he : J = levels.filter (fun t ↦ s ≤ t) := by
          ext t
          constructor
          · intro ht
            refine Finset.mem_filter.mpr ⟨?_, Finset.min'_le J t ht⟩
            rcases hJ with rfl | ⟨r, hr⟩
            · exact ht
            · rw [hr] at ht
              exact (Finset.mem_filter.mp ht).1
          · intro ht
            rcases Finset.mem_filter.mp ht with ⟨ht', hst⟩
            rcases hJ with rfl | ⟨r, hr⟩
            · exact ht'
            · have hrs : r < s := (Finset.mem_filter.mp (hr ▸ hs)).2
              rw [hr]
              exact Finset.mem_filter.mpr ⟨ht', hrs.trans_le hst⟩
        obtain ⟨y, hy⟩ := hstep s hs' x (he ▸ hx) hz
        have hlt : (levels.filter (fun t ↦ s < t)).card < n := by
          rw [← h, he]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro t ht
            obtain ⟨ht', ht's⟩ := Finset.mem_filter.mp ht
            exact Finset.mem_filter.mpr ⟨ht', ht's.le⟩
          ·
            intro hEq
            have hm : s ∈ levels.filter (fun t ↦ s ≤ t) := Finset.mem_filter.mpr ⟨hs', le_rfl⟩
            exact (lt_irrefl s) (Finset.mem_filter.mp (hEq.symm ▸ hm)).2
        have hz' : g (x - f y) = 0 := by
          have hfy : g (f y) = 0 := LinearMap.congr_fun hgf y
          rw [map_sub, hz, hfy, sub_zero]
        obtain ⟨z, hz₀⟩ := ih _ hlt _ (Or.inr ⟨s, rfl⟩) _ hy hz' rfl
        exact ⟨z + y, by rw [map_add, hz₀, sub_add_cancel]⟩
      · have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJn
        rw [he, h₀, Submodule.mem_bot] at hx
        exact ⟨0, (f.map_zero).trans hx.symm⟩
  intro x
  constructor
  · exact hex levels (Or.inl rfl) x (hF.symm ▸ Submodule.mem_top)
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun hgf y

end ClassicalFPP

import AlgebraicFPP.Symplectic.QuaternionicBalancedPairs
import AlgebraicFPP.Symplectic.QuaternionicContentBalance
import AlgebraicFPP.SymmetricPlanes

/-! Existence and uniqueness of the quaternionic fine Cartan from symmetry. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionFive.CartanData

theorem opposite_cartan (f : CartanData) : f.cartan.map opposite = f.cartan := by
  have ho : opposite ∘ opposite = id := by funext z; simp [opposite]
  have hf : opposite ∘ (fun x : ℝ ↦ (x,(0 : ℝ))) = (fun x ↦ (x,0)) := by
    funext x
    simp [opposite]
  change (((f.upper + f.lower).map (fun x ↦ (x,(0 : ℝ))) + f.pairs) +
    f.pairs.map opposite).map opposite = _
  rw [Multiset.map_add, Multiset.map_add,Multiset.map_map,Multiset.map_map,ho,hf,
    Multiset.map_id, add_right_comm]
  rfl

variable {ι : Type*} [Fintype ι]

private theorem count_labels (g : ι → ℝ × ℝ) (x : ℝ × ℝ) :
    (Finset.univ.val.map g).count x = ∑ i, if x = g i then (1 : ℕ) else 0 := by
  rw [Multiset.count_map,Finset.sum_boole,Nat.cast_id]
  rfl

theorem opposite_labels_iff (c u : ι → ℝ) (hc : ∀ i, 0 < c i) :
    let M := Finset.univ.val.map fun i ↦ (c i,u i)
    M.map opposite = M ↔ SymmetricDifferences c u := by
  dsimp only
  rw [Multiset.map_map]
  constructor
  · intro h F _
    have h' := congrArg (fun w : Multiset (ℝ × ℝ) ↦ (w.map (fun z ↦ F z.1 z.2)).sum) h
    simp only [Multiset.map_map] at h'
    exact h'.symm
  · intro h
    apply Multiset.ext.mpr
    intro x
    rw [count_labels,count_labels]
    let F (r t : ℝ) : ℕ := if r = 0 then 0 else if x = (r,t) then 1 else 0
    have e := (h F (by simp [F])).symm
    refine Eq.trans ?_ (e.trans ?_) <;> apply Finset.sum_congr rfl <;> intro i _
    · by_cases he : x = (c i,-u i) <;> simp [F,(hc i).ne',opposite,he]
    · by_cases he : x = (c i,u i) <;> simp [F,(hc i).ne',he]

variable {p q : ℕ}

/-- Symmetry at every content is the only condition on the real split
coordinates. The compact rows supply the multiplicity bound. -/
theorem existsUnique_iff_symmetric (c v : Fin p ⊕ Fin q → ℝ) (hc : ∀ i, 0 < c i)
    (hb : ∀ x, let A := Finset.univ.val.map (c ∘ Sum.inl)
               let B := Finset.univ.val.map (c ∘ Sum.inr)
               A.count x ≤ B.count x + 1 ∧ B.count x ≤ A.count x + 1) :
    (∃! f : CartanData, f.Rows c ∧ f.Spectrum c v) ↔
      SymmetricDifferences c (fun i ↦ v i - c i) := by
  have he := opposite_labels_iff c (fun i ↦ v i - c i) hc
  dsimp only at he
  rw [← he]
  constructor
  · rintro ⟨f,⟨_,h⟩,_⟩
    unfold Spectrum at h
    rw [← h]
    exact opposite_cartan f
  · intro h
    let M := Finset.univ.val.map (fun i ↦ (c i,v i - c i))
    have hm : M.map Prod.fst =
        Finset.univ.val.map (c ∘ Sum.inl) + Finset.univ.val.map (c ∘ Sum.inr) := by
      unfold M
      rw [Multiset.map_map]
      change (Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr).map c = _
      rw [Multiset.map_add,Multiset.map_map,Multiset.map_map]
    obtain ⟨f,ha,hb',hm'⟩ := of_opposites _ _ M hb hm h
    have hr : f.Rows c := ⟨ha,hb'⟩
    have hv : f.Spectrum c v := hm'
    exact ⟨f,⟨hr,hv⟩,fun g hg ↦ eq_of_spectrum hg.1 hr hg.2 hv⟩

theorem existsUnique_at_contents {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (v : Fin p ⊕ Fin q → ℝ) :
    let c := fun i ↦ content (sites α β) (Sum.elim (site α) (site β) i)
    (∃! f : CartanData, f.Rows c ∧ f.Spectrum c v) ↔
      SymmetricDifferences c (fun i ↦ v i - c i) := by
  intro c
  refine existsUnique_iff_symmetric c v ?_ (quaternionic_content_balance hα hβ)
  intro i
  have hm : Sum.elim (site α) (site β) i ∈ sites α β := by
    rw [← enumeration_sites α β finSumFinEquiv.symm]
    exact Multiset.mem_map.mpr ⟨finSumFinEquiv i,
      Finset.mem_val.mpr (Finset.mem_univ _),by simp⟩
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (content_ge_half hα hβ hm)

end ClassicalFPP.SectionFive.CartanData

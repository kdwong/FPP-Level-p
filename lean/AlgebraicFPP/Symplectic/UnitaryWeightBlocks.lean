import ClassicalFPP.SectionFourUnitaryDatumTranslation
import AlgebraicFPP.UnitarySymmetricCharacter
import AlgebraicFPP.Symplectic.SiegelBlockLowest

/-! Recovery of the blocks from an arbitrary dominant integral weight,
and of their exponents from the labelled symmetry on the two rows. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option quotPrecheck false

namespace ClassicalFPP
open SectionFive SectionFive.SiegelBlocks SectionSix

variable {p q : ℕ}


open SectionFour

private theorem unitary_integer_row {n : ℕ} (v : Fin n → ℝ) (hv : Antitone v)
    (hi : ∀ i, ∃ a : ℤ, v i = a) :
    ∃ b : ℤ, ∀ k : ℤ, b ≤ k →
      ∃ α : SectionFive.Weight n, Antitone α ∧ ∀ i, v i + k = (α i : ℝ) + n + 1 := by
  choose f hf using hi
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i ↦ (n : ℤ) + 1 - f i)).bddAbove
  refine ⟨b,fun k hk ↦ ⟨fun i ↦ (f i + k - n - 1).toNat,?_,?_⟩⟩
  · intro i j hij
    have h := hv hij
    rw [hf,hf] at h
    have hji : f j ≤ f i := by exact_mod_cast h
    exact Int.toNat_le_toNat (by omega)
  intro i
  have hl : (n : ℤ) + 1 - f i ≤ b := hb ⟨i,rfl⟩
  have he : f i + k = (((f i + k - n - 1).toNat : ℕ) : ℤ) + n + 1 := by omega
  rw [hf]
  exact_mod_cast he

theorem UnitaryWeight.IsDominantIntegral.two_rows {u : UnitaryWeight p q}
    (h : u.IsDominantIntegral) :
    ∃ (t : ℤ) (α : SectionFive.Weight p) (β : SectionFive.Weight q),
      Antitone α ∧ Antitone β ∧ translateUnitaryWeight u t = quaternionicUnitaryWeight α β := by
  obtain ⟨r,hr⟩ := unitary_integer_row u.top h.1 h.2.2.1
  obtain ⟨s,hs⟩ := unitary_integer_row u.bottom h.2.1 h.2.2.2
  obtain ⟨α,ha,ht⟩ := hr (max r s) (le_max_left _ _)
  obtain ⟨β,hb,hu⟩ := hs (max r s) (le_max_right _ _)
  exact ⟨max r s,α,β,ha,hb,congrArg₂ UnitaryWeight.mk (funext ht) (funext hu)⟩

private theorem unitary_remove_shift {u : UnitaryWeight p q} {d : UnitaryBlockDatum p q}
    {t : ℤ} (h : d.lowestWeight = translateUnitaryWeight u t) :
    (translateUnitaryDatum d (-t)).lowestWeight = u := by
  rw [translateUnitaryDatum_lowestWeight,h,translateUnitaryWeight_add,add_neg_cancel,
    translateUnitaryWeight_zero]

theorem UnitaryWeight.IsDominantIntegral.blocks {u : UnitaryWeight p q}
    (h : u.IsDominantIntegral) :
    ∃ d : UnitaryBlockDatum p q, d.IsValid ∧ d.lowestWeight = u := by
  obtain ⟨t,α,β,ha,hb,hw⟩ := h.two_rows
  obtain ⟨d,hd⟩ := exists_oriented ha hb
  exact ⟨translateUnitaryDatum d (-t),(translateUnitaryDatum_valid_iff _ _).mpr (hd.valid ha hb),
    unitary_remove_shift ((hd.lowest ha hb).trans hw.symm)⟩

namespace UnitaryBlockDatum
variable (d : UnitaryBlockDatum p q)

def rowContent (j : Fin p ⊕ Fin q) : ℝ :=
  (d.block (Sum.elim d.topBlock d.bottomBlock j)).content

theorem of_row_symmetry (hd : d.IsValid) (v : Fin p ⊕ Fin q → ℝ)
    (hs : ∀ F : ℝ → ℝ → ℕ, (∑ j, F (d.rowContent j) (v j - d.rowContent j)) =
      ∑ j, F (d.rowContent j) (-(v j - d.rowContent j))) :
    ∃ e : UnitaryBlockDatum p q, e.IsValid ∧ e.lowestWeight = d.lowestWeight ∧
      e.LabelledCharacter v := by
  obtain ⟨t,α,β,ha,hb,hw⟩ := hd.2.2.2.2.2.2.two_rows
  have h₀ := (translateUnitaryDatum_valid_iff d t).mpr hd
  have he := (translateUnitaryDatum_lowestWeight d t).trans hw
  have hc (j) : quaternionicContentCoordinates α β j = d.rowContent j + t - offset p q := by
    rw [SiegelBlocks.coordinate α β h₀ he]
    exact congrArg (fun x : ℝ ↦ x - offset p q)
      (translateUnitaryBlock_content (d.block (Sum.elim d.topBlock d.bottomBlock j)) t)
  have hv (j) : v j + t - offset p q - quaternionicContentCoordinates α β j =
      v j - d.rowContent j := by rw [hc]; ring
  obtain ⟨e,he',hl,π,hπ,hv'⟩ := unitary_datum_of_symmetry ha hb (fun j ↦ v j + t)
    (by
      intro F _
      simp only [hv]
      simp only [hc]
      exact hs (fun x y ↦ F (x + t - offset p q) y))
  refine ⟨translateUnitaryDatum e (-t),(translateUnitaryDatum_valid_iff _ _).mpr he',
    unitary_remove_shift (hl.trans hw.symm),π,hπ,fun i ↦ ?_⟩
  change v (π i) = (translateUnitaryBlock (e.block i.1) (-t)).content + e.splitExponent i
  rw [translateUnitaryBlock_content,Int.cast_neg]
  have hi : v (π i) + t = (e.block i.1).content + e.splitExponent i := hv' i
  linarith

theorem of_row_reflection (hd : d.IsValid) (v : Fin p ⊕ Fin q → ℝ)
    (σ : Equiv.Perm (Fin p ⊕ Fin q)) (hc : ∀ j, d.rowContent (σ j) = d.rowContent j)
    (hv : ∀ j, v (σ j) = 2 * d.rowContent j - v j) :
    ∃ e : UnitaryBlockDatum p q, e.IsValid ∧ e.lowestWeight = d.lowestWeight ∧
      e.LabelledCharacter v := by
  refine d.of_row_symmetry hd v (fun F ↦ ?_)
  rw [← Equiv.sum_comp σ (fun j ↦ F (d.rowContent j) (v j - d.rowContent j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc,hv]
  congr 1
  ring

end UnitaryBlockDatum
end ClassicalFPP

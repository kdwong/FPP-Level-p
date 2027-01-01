import SharedGK.Modules.Basic
import AlgebraicFPP.SignedCartanRecovery
import AlgebraicFPP.Symplectic.SplitCartanAssembly

/-! The signed Weyl convention on the fine Levi of §4. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 420000

namespace ClassicalFPP.SectionFour.RealFineSupport
variable (d : RealFineSupport)

theorem compact_of_cartan : d.cartan.map Prod.fst = d.compact := by
  simp only [cartan,compact,Multiset.map_add,Multiset.map_map,Function.comp_def,
    Multiset.map_const',add_assoc]
  rw [show (fun x : ℝ ↦ x) = id from rfl,Multiset.map_id]

/-- The split part is added before choosing the positive compact representative. -/
def orientEntry (z : ℝ × ℝ) : ℝ × ℝ :=
  (|z.1|, if 0 < z.1 then z.1 + z.2 else -(z.1 + z.2))

theorem signed_of_cartan :
    (d.cartan.filter (fun z ↦ z.1 ≠ 0)).map orientEntry = d.signedBlocks := by
  have hu : ∀ x ∈ d.single, x ≠ 0 := by
    rintro x hx rfl
    exact d.regular 0 hx (by simpa using hx)
  have hv (z) (hz : z ∈ d.planes) : z.1 ≠ 0 := (d.positive z hz).ne'
  simp only [cartan,Multiset.filter_add,Multiset.filter_map,Function.comp_def,neg_ne_zero,
    Multiset.filter_eq_self.mpr hu,Multiset.filter_eq_self.mpr hv,
    Multiset.filter_eq_nil.mpr (show ∀ _ ∈ d.lines, ¬ ((0 : ℝ) ≠ 0) from fun _ _ h ↦ h rfl),
    Multiset.map_zero,add_zero,Multiset.map_add,Multiset.map_map,signedBlocks]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · apply Multiset.map_congr rfl
    intro x hx
    rcases lt_or_gt_of_ne (hu x hx) with h|h
    · simp [orientEntry,h.not_gt,abs_of_neg h]
    simp [orientEntry,h,abs_of_pos h]
  · apply Multiset.map_congr rfl
    intro z hz
    simp [orientEntry,d.positive z hz,abs_of_pos (d.positive z hz)]
  · apply Multiset.map_congr rfl
    intro z hz
    simp [orientEntry,abs_of_pos (d.positive z hz),(d.positive z hz).not_gt,
      sub_eq_add_neg,add_comm]

variable {n : ℕ} {c : Fin n → ℝ} {ξ ρ : Fin n → ℂ}

private theorem compensated (x y s r : ℝ) (hx : x ≠ 0)
    (hs : |s| = 1) (hr : r = s * (x+y)) :
    (|s*x|, if 0 < s*x then r else -r) = orientEntry (x,y) := by
  rcases eq_or_eq_neg_of_abs_eq (hs.trans (abs_one (α := ℝ)).symm) with rfl|rfl
  · simp [hr,orientEntry]
  rcases lt_or_gt_of_ne hx with h|h
  · simp [hr,orientEntry,h,h.not_gt]
  · simp [hr,orientEntry,h,h.not_gt]

/-- A Weyl representative of the actual fine character gives exactly
the compact and restored multisets used by RealFineAt. -/
theorem FineCharacter.restored (h : d.FineCharacter c ξ ρ) :
    d.compact = Finset.univ.val.map c ∧
    d.signedBlocks = (Finset.univ.filter fun i ↦ c i ≠ 0).val.map
      (signedPair c (fun i ↦ (ξ i + ρ i).re)) := by
  obtain ⟨ν,hν,σ,ε,hσ⟩ := h
  constructor
  · rw [← compact_of_cartan,hν,Multiset.map_map]
    rfl
  have he : (Finset.univ : Finset (Fin n)).val.map σ = Finset.univ.val := by
    change (Finset.univ.map σ.toEmbedding).val = _
    rw [Finset.map_univ_equiv]
  have hf (i) : c (σ i) ≠ 0 ↔ c i ≠ 0 := by
    obtain ⟨hs,hc,_⟩ := hσ i
    have hn : ε i ≠ 0 := by intro hz; simp [hz] at hs
    simp [hc,hn]
  rw [← signed_of_cartan,hν,Finset.filter_val]
  conv => rhs; rw [← he]
  simp only [Multiset.filter_map,Multiset.map_map]
  simp only [Function.comp_def,hf]
  apply Multiset.map_congr rfl
  intro i hi
  obtain ⟨hs,hc,hr⟩ := hσ i
  rw [signedPair,hc]
  exact (compensated _ _ _ _ (Multiset.mem_filter.mp hi).2 hs
    (by rw [Complex.add_re,hr,sub_add_cancel])).symm

#print axioms FineCharacter.restored
end ClassicalFPP.SectionFour.RealFineSupport

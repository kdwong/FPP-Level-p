import AlgebraicFPP.Symplectic.SplitCartan
import ClassicalFPP.UnitaryBlockCharacters

/-! The fine coordinates belonging to one nonzero absolute content. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 570000
namespace ClassicalFPP.SectionFour.RealFineSupport

variable (a : ℝ) (ha : 0 < a) (B : UnitaryBlock) (hb : B.IsValid)

/-- A pair of rows contributes one plane per matched pair.
The longer row determines the sign of the unmatched coordinates. -/
def atContent : RealFineSupport where
  single := Multiset.replicate (B.topSize - B.bottomSize) a +
    Multiset.replicate (B.bottomSize - B.topSize) (-a)
  planes := Finset.univ.val.map (fun i ↦ (a, B.exponent i))
  lines := 0
  regular := by
    intro x hx hn
    simp only [Multiset.mem_add,Multiset.mem_replicate] at hx hn
    rcases hx with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> rcases hn with ⟨hn,he⟩ | ⟨hn,he⟩
    · linarith
    · omega
    · omega
    · linarith
  positive := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact ha
  dominant := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact hb.2.2.2 i

theorem atContent_compact :
    (atContent a ha B hb).compact =
      Multiset.replicate B.topSize a + Multiset.replicate B.bottomSize (-a) := by
  have ht : B.topSize - B.bottomSize + min B.topSize B.bottomSize = B.topSize := by omega
  have hq : B.bottomSize - B.topSize + min B.topSize B.bottomSize = B.bottomSize := by omega
  simp only [compact,atContent,Multiset.map_map, Function.comp_def, Multiset.map_const',
    Finset.card_val,Finset.card_univ,Fintype.card_fin,Multiset.map_replicate,Multiset.card_zero,
    Multiset.replicate_zero,add_zero]
  rw [add_add_add_comm,← Multiset.replicate_add,← Multiset.replicate_add,ht,hq]

/-- Undoing the common translation of a unitary factor restores the
two signed coordinates of each pair, including repeated exponents. -/
theorem atContent_signed (δ : ℝ) (hc : B.content = a + δ) :
    (atContent a ha B hb).signedBlocks =
      (B.signedCoordinateList : Multiset ℝ).map (fun t ↦ (a,t - δ)) := by
  have ht : B.topSize + B.bottomSize - 2 * min B.topSize B.bottomSize =
      (B.topSize - B.bottomSize) + (B.bottomSize - B.topSize) := by omega
  have hp (i) : B.content + B.exponent i - δ = a + B.exponent i := by rw [hc]; ring
  have hn (i) : B.content - B.exponent i - δ = a - B.exponent i := by rw [hc]; ring
  have h₀ : B.content - δ = a := sub_eq_iff_eq_add.mpr hc
  simp only [signedBlocks,atContent,UnitaryBlock.signedCoordinateList,
    ← Multiset.coe_add,Multiset.coe_replicate,← Fin.univ_val_map,Multiset.map_add,
    Multiset.map_map,Function.comp_def,Multiset.map_replicate,abs_neg,abs_of_pos ha,
    hp,hn,h₀,ht,Multiset.replicate_add]
  ac_rfl

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (k : Fin d.length) (hl : d.length = 1)

include hd hl in
theorem single_datum_sizes :
    (d.block k).topSize = p ∧ (d.block k).bottomSize = q := by
  have he : ∀ i : Fin d.length, i = k := by
    intro i
    apply Fin.ext
    omega
  constructor
  · rw [← hd.2.2.1 k]
    simp [fun i ↦ he (d.topBlock i)]
  · rw [← hd.2.2.2.1 k]
    simp [fun i ↦ he (d.bottomBlock i)]

include hl in
theorem single_datum_list : d.signedCoordinateList = (d.block k).signedCoordinateList := by
  have he : List.ofFn d.block = [d.block k] := by
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp
      (show (List.ofFn d.block).length = 1 by simp [hl])
    have hm : d.block k ∈ List.ofFn d.block := List.mem_ofFn.mpr ⟨k,rfl⟩
    rw [hx,List.mem_singleton] at hm
    rw [hx,hm]
  simp [UnitaryBlockDatum.signedCoordinateList,he]

end ClassicalFPP.SectionFour.RealFineSupport

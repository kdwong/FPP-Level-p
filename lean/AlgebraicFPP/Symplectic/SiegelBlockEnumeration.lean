import AlgebraicFPP.Symplectic.SiegelBlockExponents
import AlgebraicFPP.Symplectic.SiegelBlockLabels

/-! Recovery of the block datum from the two rows and the split coordinates. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFive
namespace SiegelBlocks

open SymplecticSum Rows
variable {p q : ℕ} {α : Weight p} {β : Weight q}

/-- An equality of multisets determines a matching of the labelled indices. -/
theorem match_multisets {I J A : Type} [Fintype I] [Fintype J] (f : I → A) (g : J → A)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  have card {T : Type} [Fintype T] (v : T → A) (x : A) :
      Fintype.card {i // v i = x} = (Finset.univ.val.map v).count x := by
    rw [Fintype.card_subtype,count_map,Finset.sum_boole,Nat.cast_id]
    congr 1
    exact Finset.filter_congr fun i _ ↦ eq_comm
  have he (x : A) : Fintype.card {i // f i = x} = Fintype.card {j // g j = x} := by
    rw [card,card,h]
  let u := fun x ↦ Fintype.equivOfCardEq (he x)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight u).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e,fun i ↦ (u (f i) ⟨i,rfl⟩).property.symm⟩

/-- The oriented blocks, including every repeated exponent and every
unmatched entry, recover the complete fine Cartan datum. -/
theorem exists_datum (ha : Antitone α) (hb : Antitone β)
    {f : CartanData} (hf : f.Rows (quaternionicContentCoordinates α β)) :
    ∃ (d : UnitaryBlockDatum p q) (hd : d.IsValid),
      d.lowestWeight = quaternionicUnitaryWeight α β ∧ cartan d hd (offset p q) = f := by
  obtain ⟨a,h⟩ := exists_oriented ha hb
  obtain ⟨d,hd,he,hp⟩ := assign_exponents (h.valid ha hb) (h.lowest ha hb) hf
  have hh := block_rows α β hd he
  have h₁ := hh.1.trans hf.1.symm
  have h₂ := hh.2.trans hf.2.symm
  unfold CartanData.top at h₁
  unfold CartanData.bottom at h₂
  rw [hp] at h₁ h₂
  exact ⟨d,hd,he,CartanData.eq_of_components (add_right_cancel h₁) (add_right_cancel h₂) hp⟩

/-- The label matching also respects the actual block of each row entry. -/
theorem of_labels (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (he : d.lowestWeight = quaternionicUnitaryWeight α β)
    (u : Fin p ⊕ Fin q → ℂ) (hr : ∀ i, (u i).im = 0)
    (hs : (cartan d hd (offset p q)).cartan =
      Finset.univ.val.map (fun i ↦ (quaternionicContentCoordinates α β i,
        (u i).re - Rows.centre α β (quaternionicContentCoordinates α β i)))) :
    BlockCharacter d (p+q+1) u := by
  rw [spectrum] at hs
  obtain ⟨e,hh⟩ := match_multisets _ _ hs
  have h₁ (i : d.SplitSlot) : Sum.elim d.topBlock d.bottomBlock (e i) = i.1 := by
    apply (label_strictMono d hd (offset p q)).injective
    rw [← coordinate α β hd he]
    exact (congrArg Prod.fst (hh i)).symm
  refine ⟨e,h₁,fun i ↦ ?_⟩
  have h₂ : d.splitExponent i = (u (e i)).re -
      Rows.centre α β (quaternionicContentCoordinates α β (e i)) :=
    congrArg Prod.snd (hh i)
  rw [coordinate α β hd he,h₁,factor_centre α β hd he] at h₂
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.natCast_re,
      Nat.cast_add,Nat.cast_one,Complex.one_re]
    linarith only [h₂]
  · simp [hr]

end SiegelBlocks
end ClassicalFPP.SectionFive

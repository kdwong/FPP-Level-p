import AlgebraicFPP.UnitaryLabelledCharacter
import AlgebraicFPP.Symplectic.SiegelBlockEnumeration
import AlgebraicFPP.Symplectic.QuaternionicSymmetricRows

/-! Recovery of the labelled infinitesimal character from the symmetry
of the split coordinates within each content. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
open SectionFive SectionFive.SiegelBlocks SectionSix
variable {p q : ℕ} {α : SectionFive.Weight p} {β : SectionFive.Weight q}

/-- The two rows may be shifted by a determinant so that the same
integral row calculation applies to every connected unitary cover. -/
theorem unitary_datum_of_symmetry (ha : Antitone α) (hb : Antitone β)
    (v : Fin p ⊕ Fin q → ℝ)
    (hs : SymmetricDifferences (quaternionicContentCoordinates α β)
      (fun i ↦ v i - offset p q - quaternionicContentCoordinates α β i)) :
    ∃ d : UnitaryBlockDatum p q, d.IsValid ∧ d.lowestWeight = quaternionicUnitaryWeight α β ∧
      d.LabelledCharacter v := by
  let u := fun i ↦ v i - offset p q
  obtain ⟨f,⟨hf,hv⟩,_⟩ := (CartanData.existsUnique_at_contents ha hb u).mpr hs
  obtain ⟨d,hd,he,hf'⟩ := exists_datum ha hb hf
  have ht : (cartan d hd (offset p q)).cartan =
      Finset.univ.val.map (fun i ↦ (quaternionicContentCoordinates α β i,
        u i - quaternionicContentCoordinates α β i)) := by
    rw [hf']
    exact hv
  rw [SectionFive.SiegelBlocks.spectrum] at ht
  obtain ⟨e,hh⟩ := match_multisets _ _ ht
  have h₁ (i : d.SplitSlot) : Sum.elim d.topBlock d.bottomBlock (e i) = i.1 := by
    apply (label_strictMono d hd (offset p q)).injective
    rw [← coordinate α β hd he]
    exact (congrArg Prod.fst (hh i)).symm
  refine ⟨d,hd,he,e,h₁,fun i ↦ ?_⟩
  have h₂ : d.splitExponent i = u (e i) - quaternionicContentCoordinates α β (e i) :=
    congrArg Prod.snd (hh i)
  rw [coordinate α β hd he,h₁] at h₂
  unfold label u at h₂
  linarith

end ClassicalFPP

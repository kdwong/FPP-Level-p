import ClassicalFPP.SectionSixSignedPairing
import ClassicalFPP.SectionSixSimpleRoot
import ClassicalFPP.SectionSixLongRoot

/-! The ordinary gap and the two terminal alternatives for an arbitrary
positive system in the orthogonal Cartan. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ClassicalFPP.SectionSix

variable {J I M N : Type*} [Finite J] [Fintype I] [DecidableEq I]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {R : RootPairing J ℂ M N} [R.IsRootSystem] {x : M}
  {α : J} {pos : J → Prop} (H : SimpleViolation R x α pos)
  (e : Basis I ℂ M) {d : ℕ} (he : Set.range R.root = compactRowCoordinateRoots (Fin (d % 2)) e)
include H he

private theorem short_alternative (hd : Nonempty (Fin (d % 2))) (i : I) (s : Bool)
    (hα : R.root α = withSign s (e i)) :
    IntegralDatum.Violation d (fun k ↦ (e.repr x k).re) := by
  obtain ⟨β, hβ, hv⟩ := signed_short_value R x e he hd i s
  have hw := H.width
  rw [R.root.injective (hα.trans hβ.symm), hv] at hw
  refine Or.inr (Or.inl ⟨by have := hd.some.isLt; omega, ?_⟩)
  intro j
  have hi : 1 / 2 < withSign s (e.repr x i).re := by linarith
  by_cases hij : i = j
  · subst j
    exact hi.trans_le ((le_abs_self _).trans_eq (abs_withSign _ _))
  by_contra! hsmall
  have hn (t : Bool) (γ : J) (hγ : R.root γ = withSign t (e j)) (hp : pos γ) : False := by
    obtain ⟨η, hη, hu⟩ := signed_long_value R x e he i j hij s t
    refine H.simple η γ (by rw [hα, hη, hγ, sub_add_cancel]) (H.positive η ?_) hp
    rw [hu]
    exact sub_pos.mpr (((le_abs_self _).trans_eq (abs_withSign _ _)).trans hsmall |>.trans_lt hi)
  obtain ⟨γ, hγ, _⟩ := signed_short_value R x e he hd j false
  obtain ⟨η, hη, _⟩ := signed_short_value R x e he hd j true
  exact (H.opposite γ η (by rw [hγ, hη]; rfl)).elim (hn false γ hγ) (hn true η hη)

private theorem long_alternative (i j : I) (hij : i ≠ j) (s t : Bool)
    (hα : R.root α = withSign s (e i) - withSign t (e j)) :
    IntegralDatum.Violation d (fun k ↦ (e.repr x k).re) := by
  obtain ⟨β, hβ, hv⟩ := signed_long_value R x e he i j hij s t
  have hw := H.width
  rw [R.root.injective (hα.trans hβ.symm), hv] at hw
  refine IntegralDatum.violation_of_long hij (abs_withSign s _) (abs_withSign t _) hw ?_ ?_
  · intro k hki hkj y hy
    have ht : ∃ u, y = withSign u (e.repr x k).re := by
      rcases abs_eq_abs.mp hy with h | h
      · exact ⟨false, h⟩
      exact ⟨true, h⟩
    obtain ⟨u, rfl⟩ := ht
    by_contra! hs
    obtain ⟨γ, hγ, hg⟩ := signed_long_value R x e he i k hki.symm s u
    obtain ⟨η, hη, hu⟩ := signed_long_value R x e he k j hkj u t
    exact H.simple γ η (by rw [hα, hγ, hη, sub_add_sub_cancel])
      (H.positive γ (hg.symm ▸ sub_pos.mpr hs.2))
      (H.positive η (hu.symm ▸ sub_pos.mpr hs.1))
  intro hb ha
  by_contra hd
  have hE : Nonempty (Fin (d % 2)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨γ, hγ, hg⟩ := signed_short_value R x e he hE i s
  obtain ⟨η, hη, hu⟩ := signed_short_value R x e he hE j (!t)
  rw [withSign_not] at hu hη
  exact H.simple γ η (by rw [hα, hγ, hη, sub_eq_add_neg])
    (H.positive γ (by rw [hg]; positivity))
    (H.positive η (by rw [hu]; linarith))

/-- A simple coroot exceeding one gives a gap or a terminal inequality
directly in the given coordinates. The ordering of the coordinates and
the signs of the last two entries in type D are unrestricted. -/
theorem SimpleViolation.orthogonal :
    IntegralDatum.Violation d (fun k ↦ (e.repr x k).re) := by
  have h : R.root α ∈ compactRowCoordinateRoots (Fin (d % 2)) e := he ▸ Set.mem_range_self α
  rcases h.2 with ⟨hE, i, hα | hα⟩ | ⟨i, j, hij, hα | hα | hα⟩
  · exact short_alternative H e he hE i false hα
  · exact short_alternative H e he hE i true hα
  · exact long_alternative H e he i j hij false false hα
  · exact long_alternative H e he i j hij false true (by simpa [withSign] using hα)
  · exact long_alternative H e he i j hij true false
      (by simpa [withSign, sub_eq_add_neg, add_comm] using hα)

end ClassicalFPP.SectionSix

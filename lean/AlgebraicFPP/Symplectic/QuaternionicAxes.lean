import AlgebraicFPP.Symplectic.QuaternionicRows
import Mathlib.Data.Finset.Image
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Fintype.Sum

/-! The restriction of compact rows and joint labels to a set of axes. -/

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ClassicalFPP.SectionFive

variable {p q r t : ℕ} {b : Bool} {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}

theorem RowAxes.injective (he : RowAxes b e) : Function.Injective e := by
  cases b
  · simp only [RowAxes,Bool.false_eq_true,↓reduceIte] at he
    obtain ⟨a,d,ha,hd,rfl⟩ := he
    rintro (i|i) (j|j) h <;> simp only [Sum.map_inl,Sum.map_inr] at h
    · exact congrArg Sum.inl (ha.injective (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (hd.injective (Sum.inr.inj h))
  · simp only [RowAxes,↓reduceIte] at he
    obtain ⟨a,d,ha,hd,rfl⟩ := he
    rintro (i|i) (j|j) h <;> simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply] at h
    · exact congrArg Sum.inl (ha.injective (Sum.inr.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (hd.injective (Sum.inl.inj h))

namespace CartanData

theorem filter_axes {I J A : Type} [Fintype I] [Fintype J] (g : I → A)
    (P : A → Prop) [DecidablePred P] (a : J → I) (ha : Function.Injective a)
    (hr : ∀ i, P (g i) ↔ i ∈ Set.range a) :
    (Finset.univ.val.map g).filter P = Finset.univ.val.map (g ∘ a) := by
  let u : J ↪ I := ⟨a,ha⟩
  have h : (Finset.univ.filter fun i ↦ P (g i)) = Finset.univ.map u := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and,hr]
    rfl
  rw [Multiset.filter_map]
  change (Finset.univ.filter fun i ↦ P (g i)).val.map g = _
  rw [h]
  change (Finset.univ.val.map (fun j ↦ a j)).map g = _
  rw [Multiset.map_map]

theorem cartan_restricted (f : CartanData) (S : Set ℝ) (b : Bool) :
    ((f.restrict S).orient b).cartan = f.cartan.filter (fun z ↦ z.1 ∈ S) := by
  cases b <;> simp [orient,cartan,restrict,Multiset.filter_map,Multiset.map_add,
    add_assoc,add_left_comm,add_comm]

variable {c : Fin p ⊕ Fin q → ℝ} {f : CartanData} {S : Set ℝ}

/-- Selecting a union of complete content fibres retains one entry
per selected axis, and reversing the rows interchanges their order. -/
theorem Rows.on_axes (h : f.Rows c) (he : RowAxes b e)
    (hr : ∀ i, c i ∈ S ↔ i ∈ Set.range e) :
    ((f.restrict S).orient b).Rows (c ∘ e) := by
  have hu : (f.restrict S).top = (Finset.univ.val.map (c ∘ Sum.inl)).filter (· ∈ S) := by
    rw [← h.1]
    simp [top,restrict,Multiset.filter_map]
  have hl : (f.restrict S).bottom = (Finset.univ.val.map (c ∘ Sum.inr)).filter (· ∈ S) := by
    rw [← h.2]
    simp [bottom,restrict,Multiset.filter_map]
  cases b
  · simp only [RowAxes,Bool.false_eq_true,↓reduceIte] at he
    obtain ⟨a,d,ha,hd,rfl⟩ := he
    constructor
    · refine hu.trans (filter_axes _ _ a ha.injective ?_)
      intro i
      simpa [Set.mem_range,Sum.exists] using hr (.inl i)
    · refine hl.trans (filter_axes _ _ d hd.injective ?_)
      intro j
      simpa [Set.mem_range,Sum.exists] using hr (.inr j)
  · simp only [RowAxes,↓reduceIte] at he
    obtain ⟨a,d,ha,hd,rfl⟩ := he
    constructor
    · refine hl.trans (filter_axes _ _ a ha.injective ?_)
      intro j
      simpa [Set.mem_range,Sum.exists] using hr (.inr j)
    · refine hu.trans (filter_axes _ _ d hd.injective ?_)
      intro i
      simpa [Set.mem_range,Sum.exists] using hr (.inl i)

/-- The split coordinate is attached to its compact content. -/
theorem Spectrum.on_axes {I J : Type} [Fintype I] [Fintype J]
    {c v : I → ℝ} (h : f.Spectrum c v) (a : J → I) (ha : Function.Injective a)
    (hr : ∀ i, c i ∈ S ↔ i ∈ Set.range a) (b : Bool) :
    ((f.restrict S).orient b).Spectrum (c ∘ a) (v ∘ a) := by
  unfold Spectrum at h ⊢
  rw [cartan_restricted,h]
  exact filter_axes (fun i ↦ (c i,v i - c i)) (fun z ↦ z.1 ∈ S) a ha hr

end CartanData
end ClassicalFPP.SectionFive

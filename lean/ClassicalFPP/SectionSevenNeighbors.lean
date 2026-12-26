import ClassicalFPP.SectionSevenPosition
import ClassicalFPP.SectionSixVectorRule
import ClassicalFPP.SectionFourRectangleWitnessChoice

/-! Dominant vector neighbours on the genuine lattice. Each integral
coordinate w denotes the half-integer w + 1/2, including w = -1. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
open ClassicalFPP.SectionFive (minusculeShift)
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP.SectionSeven

variable {a b ε δ n : ℕ} {α : Weight a} {β : Weight b} {i : Fin a}

/-- A component prescribed by the compact vector tensor rule. The
unchanged component in odd dimension includes the case of Spin(1). -/
def Neighbor (ε : ℕ) (α : Weight a) (w : Fin a → ℤ) : Prop :=
  ((∃ i, w = minusculeShift α i) ∧ DominantRow ε (fun j ↦ 2 * w j + 1)) ∨
  (ε = 1 ∧ w = fun j ↦ (α j : ℤ))

theorem raise_neighbor (h : RaiseFree α i) (ha : Antitone α) :
    Neighbor ε α (minusculeShift α (.inl i)) := by
  obtain ⟨h₁, h₂⟩ := h.admissible ha
  exact .inl ⟨⟨_, rfl⟩, dominantRow_of_nonneg
    (fun j k hjk ↦ by linarith [h₁ hjk]) (fun j ↦ by linarith [h₂ j])⟩

/-- The final even half may be negated. -/
def CanLower (ε : ℕ) (α : Weight a) (i : Fin a) : Prop :=
  (∀ j, i < j → α j < α i) ∧ (ε = 1 → 0 < α i)

theorem lower_neighbor (h : CanLower ε α i) (ha : Antitone α) :
    Neighbor ε α (minusculeShift α (.inr i)) := by
  refine .inl ⟨⟨_, rfl⟩, ?_, ?_⟩
  · intro j k hjk
    have := ha hjk.le
    simp only [minusculeShift, Sum.elim_inr, abs_le]
    split_ifs <;> first | omega | subst j; have := h.1 k hjk; omega
  intro he j
  have := h.2 he
  simp only [minusculeShift, Sum.elim_inr]
  split_ifs <;> first | omega | subst j; omega

section
open private ClassicalFPP.SectionSix.no_tie from ClassicalFPP.SectionSixRowDirection
variable (hα : Antitone α) (hβ : Antitone β)
  (f : Fin n ↪o Fin a) (w : Fin n → ℝ) (z : ℝ)
  (hs : ∀ i, (site α ε (f i) : ℝ) = w i + n - 1 - 2 * i.val + z)
  (hp : ∀ i, 0 < spinContent α β ε δ (f i))
  (maximal : ∀ i k, 0 < spinContent α β ε δ k →
    |spinContent α β ε δ (f i) - spinContent α β ε δ k| ≤ 1 → k ∈ Set.range f)

include hα hβ hs hp maximal in
theorem lower_in_chain (i : Fin n) (hl : UnitaryWeight.LowerStrict w i)
    (ok : ¬ Blocked α β ε δ (f i)) : CanLower ε α (f i) := by
  have ha : Antitone (fun j ↦ (α j : ℤ)) := fun _ _ h ↦ Int.ofNat_le.mpr (hα h)
  rcases SectionFour.lowerStrict_or_adjacent_equal _ ha (f i) with h | ⟨j, adj, he⟩
  · refine ⟨fun j hj ↦ Int.ofNat_lt.mp (h j hj), fun he ↦ ?_⟩
    by_contra! hz
    have last : (f i).val + 1 = a := by
      by_contra hn
      let j : Fin a := ⟨(f i).val + 1, by omega⟩
      have := h j (Fin.lt_def.mpr (by dsimp [j]; omega))
      omega
    exact ok ⟨hp i, .inl ⟨last, he, by omega⟩⟩
  have ht := Int.ofNat_inj.mp he
  have hj : f i < j := by omega
  have hjp : 0 < spinContent α β ε δ j :=
    (content_nonneg _ _ _).lt_of_ne fun eq ↦ ok ⟨hp i, Or.inr ⟨j, adj, ht, eq.symm⟩⟩
  have small : |spinContent α β ε δ (f i) - spinContent α β ε δ j| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (rowContent_antitone hα hβ ε δ _ hj.le))]
    exact le_of_not_gt fun hg ↦ (rowContent_strict_boundary hα adj hg).ne ht.symm
  obtain ⟨k, rfl⟩ := maximal i j hjp small
  exact (ClassicalFPP.SectionSix.no_tie f w z hs adj ht (hl k (f.lt_iff_lt.mp hj))).elim

end

namespace Position
variable {p q : ℕ} {d : UnitaryBlockDatum p q} {s : ℝ} (C : Position α β ε δ d s)

def topShift (u : UnitaryDirection) (i : Fin p) : Fin a → ℤ :=
  minusculeShift α (if u = .plus then .inl (C.top i) else .inr (C.top i))

def bottomShift (u : UnitaryDirection) (j : Fin q) : Fin b → ℤ :=
  minusculeShift β (if u = .plus then .inr (C.bottom j) else .inl (C.bottom j))

def permitted (u : UnitaryDirection) (i : Fin p) (j : Fin q) : Prop :=
  ¬ C.blocked (if u = .plus then false else true)
    (if u = .plus then d.bottomBlock j else d.topBlock i)

theorem neighbors (hα : Antitone α) (hβ : Antitone β) (hδ : δ ≤ 1)
    (u : UnitaryDirection) (i : Fin p) (j : Fin q)
    (dom : (d.lowestWeight.shift u i j).IsDominantIntegral)
    (ok : C.permitted u i j) :
    Neighbor ε α (C.topShift u i) ∧ Neighbor δ β (C.bottomShift u j) := by
  have hs := SectionFour.unitaryWeight_directionalStrict_of_shift_dominant _ _ _ _ dom
  let T := C.translate hδ
  have hb := addOne_antitone hβ
  cases u
  · have lower : ¬ Blocked β α δ ε (C.bottom j) := fun h ↦ ok ⟨j, rfl, h⟩
    refine ⟨raise_neighbor (raise_free_in_chain hα hb T.top d.lowestWeight.top T.shift
      T.top_site T.top_positive T.top_maximal i hs.1) hα, ?_⟩
    exact lower_neighbor (lower_in_chain hβ hα C.bottom d.lowestWeight.bottom C.shift
        C.bottom_site C.bottom_positive C.bottom_maximal j hs.2 lower) hβ
  have lower : ¬ Blocked α β ε δ (C.top i) := fun h ↦ ok ⟨i, rfl, h⟩
  have h := raise_free_in_chain hb hα T.bottom d.lowestWeight.bottom T.shift
    T.bottom_site T.bottom_positive T.bottom_maximal j hs.2
  have h' : RaiseFree β (C.bottom j) := fun k hk ↦ Nat.lt_of_add_lt_add_right (h k hk)
  exact ⟨lower_neighbor (lower_in_chain hα hβ C.top d.lowestWeight.top C.shift
    C.top_site C.top_positive C.top_maximal i hs.1 lower) hα, raise_neighbor h' hβ⟩

end Position
end ClassicalFPP.SectionSeven

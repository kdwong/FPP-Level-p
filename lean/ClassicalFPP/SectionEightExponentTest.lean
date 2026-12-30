import SharedGK.Modules.Basic
import ClassicalFPP.SectionEightExponentGap

/-! The fundamental parallelepiped test on the originally ordered list
of reduced-norm exponents. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionEight
namespace Exponents

variable {r δ : ℕ} {x : Fin (r+1) → ℝ} {t : ℝ}

/-- Failure at the end of a row is determined by its last exponent
and, for an even row with more than one plane, the last two. -/
def EndFailure (x : Fin (r+1) → ℝ) (δ : ℕ) (t : ℝ) : Prop :=
  if δ = 1 then 3/2 < x (Fin.last r) + |t|
  else 1/2 < x (Fin.last r) ∧
    (0 < r → 2 < x ⟨r-1,by omega⟩ + x (Fin.last r))

theorem end_iff (hx : Antitone x) (ht : |t| ≤ 1/2) :
    TerminalFailure x δ t ↔ EndFailure x δ t := by
  have he (i : Fin (r+1)) := hx (Fin.le_last i)
  unfold EndFailure
  split
  · rename_i hδ
    refine ⟨fun h ↦ h.2.2 hδ _,fun h ↦ ?_⟩
    have hp (i) : 1 < x i := by linarith [he i]
    exact ⟨fun i ↦ by linarith [hp i],fun i j _ ↦ by linarith [hp i,hp j],
      fun _ i ↦ by linarith [he i]⟩
  rename_i hδ
  constructor
  · rintro ⟨h,hp,_⟩
    refine ⟨h _,fun hr ↦ hp _ _ ?_⟩
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_last] at this
    omega
  rintro ⟨h,hp⟩
  have hs (i j : Fin (r+1)) (hij : i < j) : 2 < x i + x j := by
    have hr : 0 < r := by omega
    have hi : i ≤ (⟨r-1,by omega⟩ : Fin (r+1)) := by
      change i.val ≤ r - 1
      omega
    exact (hp hr).trans_le (add_le_add (hx hi) (he j))
  refine ⟨fun i ↦ h.trans_le (he i),?_,fun h' ↦ (hδ h').elim⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hl | hg
  · exact hs i j hl
  rw [add_comm]
  exact hs j i hg

/-- Failure of one of the explicit inequalities on the ordered
reduced-norm exponents. -/
def Outside (x : Fin (r+1) → ℝ) (δ : ℕ) (t : ℝ) : Prop :=
  (∃ i : Fin r, 2 < x i.castSucc - x i.succ) ∨ EndFailure x δ t

theorem outside_iff {u : ℤ} (hδ : δ ≤ 1) (hu : -1 ≤ u ∧ u ≤ 1)
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i) :
    OutsideDeterminantSpectrum x δ u ↔ Outside x δ ((u:ℝ)/2) := by
  have hu' : (-1:ℝ) ≤ u ∧ (u:ℝ) ≤ 1 := by exact_mod_cast hu
  have ht : |(u:ℝ)/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu'.1],by linarith [hu'.2]⟩
  unfold OutsideDeterminantSpectrum Outside
  rw [terminal_iff hδ,end_iff hx ht]
  constructor
  · rintro (⟨ℓ,h,gap⟩ | hh)
    · by_cases ha : ∃ i : Fin r, 2 < x i.castSucc - x i.succ
      · exact Or.inl ha
      have hno (i : Fin r) : x i.castSucc - x i.succ ≤ 2 :=
        le_of_not_gt (fun hi ↦ ha ⟨i,hi⟩)
      exact Or.inr ((end_iff hx ht).mp (terminal_of_gap hδ hx hn ht hno gap))
    exact Or.inr hh
  rintro (⟨i,hi⟩ | hh)
  · exact Or.inl ⟨_,_,gap_of_adjacent hx hn ht i hi⟩
  exact Or.inr hh

end Exponents
end ClassicalFPP.SectionEight

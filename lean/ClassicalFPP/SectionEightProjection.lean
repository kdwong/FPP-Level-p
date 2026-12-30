import ClassicalFPP.SectionEightTies
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Metric projection at the fork of the root system of type D. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.Sites
variable {ι : Type*} [Fintype ι] {n : ℕ} {S : Sites ι} {e : ι ≃ Fin n}

/-- Increasing coordinates in the closed type D chamber. The least
coordinate may be negative, with absolute value bounded by the second. -/
def Chamber (e : ι ≃ Fin n) (q : ι → ℝ) : Prop :=
  ∀ i j, e i < e j → q i ≤ q j ∧ -q i ≤ q j

/-- Subtraction of the half sum of positive roots in increasing order. -/
def raw (S : Sites ι) (e : ι ≃ Fin n) (i : ι) : ℝ :=
  (S.radius i : ℝ) / 2 - (e i).val

/-- Characterization by the least Euclidean distance. -/
def Projects (e : ι ≃ Fin n) (x p : ι → ℝ) : Prop :=
  Chamber e p ∧ ∀ q, Chamber e q → (∑ i, (p i - x i)^2) ≤ ∑ i, (q i - x i)^2

theorem mate_content (i : ι) : S.content (S.mate i) = S.content i := by
  rw [content, content, S.eq_of_radius_eq (S.mate_radius i)]

variable (h : S.Ordered e)
include h

theorem Ordered.average (i : ι) :
    2 * S.content i = S.raw e i + S.raw e (S.mate i) := by
  have he : ((e i).val : ℝ) + (e (S.mate i)).val + 1 =
      (S.below i).card + ((S.through i).card : ℝ) := by exact_mod_cast h.positions i
  simp only [content,twiceContent,raw,mate_radius]
  push_cast
  linarith

theorem Ordered.chamber : Chamber e S.content := by
  intro i j hij
  exact ⟨S.content_mono (h i j hij.le), (neg_nonpos.mpr (S.nonnegative i)).trans
    (S.nonnegative j)⟩

theorem Ordered.pairing_nonpos (q : ι → ℝ) (hq : Chamber e q) (i : ι) :
    (S.raw e i - S.content i) * (q i - S.content i) +
    (S.raw e (S.mate i) - S.content (S.mate i)) * (q (S.mate i) - S.content (S.mate i)) ≤ 0 := by
  have ha := h.average i
  rw [mate_content]
  have hv : (S.raw e i - S.raw e (S.mate i)) * (q (S.mate i) - q i) ≥ 0 := by
    simp only [raw,mate_radius,sub_sub_sub_cancel_left]
    rcases lt_trichotomy (e i) (e (S.mate i)) with h₁|h₁|h₁
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show (e i).val ≤
        (e (S.mate i)).val from h₁.le))) (sub_nonneg.mpr (hq _ _ h₁).1)
    · simp [h₁]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast
      (show (e (S.mate i)).val ≤ (e i).val from h₁.le))) (sub_nonpos.mpr (hq _ _ h₁).1)
  rw [show S.raw e (S.mate i) = 2*S.content i - S.raw e i by linarith] at hv ⊢
  linarith

/-- The stronger squared distance inequality for every point of the
type D chamber, including points with negative least coordinate. -/
theorem Ordered.pythagorean (q : ι → ℝ) (hq : Chamber e q) :
    (∑ i, (S.content i - S.raw e i)^2) + (∑ i, (q i - S.content i)^2) ≤
      ∑ i, (q i - S.raw e i)^2 := by
  let f (i : ι) := (S.raw e i - S.content i) * (q i - S.content i)
  have hx : (∑ i, (f i + f (S.mate i))) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ h.pairing_nonpos q hq i
  have hs : (∑ i, f (S.mate i)) = ∑ i, f i := Equiv.sum_comp S.pairing f
  rw [Finset.sum_add_distrib,hs] at hx
  have he : (∑ i, (q i - S.raw e i)^2) =
      ∑ i, ((S.content i - S.raw e i)^2 + (q i - S.content i)^2 - (f i + f i)) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    ring
  rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

theorem Ordered.projects : Projects e (S.raw e) S.content := by
  refine ⟨h.chamber,fun q hq ↦ ?_⟩
  exact (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ sq_nonneg (q i - S.content i)))).trans
    (h.pythagorean q hq)

theorem Ordered.projects_iff (p : ι → ℝ) : Projects e (S.raw e) p ↔ p = S.content := by
  refine ⟨?_,fun he ↦ he.symm ▸ h.projects⟩
  intro hp
  have hs := (h.pythagorean p hp.1).trans (hp.2 _ h.chamber)
  have hz : (∑ i, (p i - S.content i)^2) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hz
  exact funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hx i (Finset.mem_univ i)))

end ClassicalFPP.SectionEight.Sites

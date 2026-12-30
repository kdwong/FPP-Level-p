import SharedGK.Modules.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The exceptional deformation in Section 7. The lowest degree of a
moving plane and the first occurrence of that degree serve different
purposes until the inducing factors have been permuted. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionSeven

def centre (k : ℕ) : ℝ := ((k : ℝ) - 1) / 2

/-- A residual plane datum before choosing the detecting index.
The last inequality is the lower bound on the absolute value of the
lower endpoint. -/
structure Planes {r : ℕ} (m : ℕ) (l : Fin r → ℕ) (x : Fin r → ℝ) (h : ℝ) : Prop where
  ordered : Antitone l
  degrees : ∀ i, 2 ≤ l i ∧ l i ≤ 2 * m + 3
  nonneg : ∀ i, 0 ≤ x i
  short : 1 / 2 < h
  endpoints : ∀ i, h ≤ |centre (l i) - x i|

variable {r m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ}

def moving (l : Fin r → ℕ) (x : Fin r → ℝ) (h : ℝ) : Finset (Fin r) :=
  Finset.univ.filter fun i ↦ centre (l i) + h ≤ x i

@[simp] theorem mem_moving (i : Fin r) :
    i ∈ moving l x h ↔ centre (l i) + h ≤ x i := by simp [moving]

/-- The first occurrence of the least degree among moving planes. -/
structure FirstDegree (l : Fin r → ℕ) (x : Fin r → ℝ) (h : ℝ) (j : Fin r) : Prop where
  occurs : ∃ i ∈ moving l x h, l i = l j
  least : ∀ i ∈ moving l x h, l j ≤ l i
  first : ∀ i, i < j → l j < l i

/-- The degree at the first occurrence is unchanged by reordering equal
degrees. The exponent at that position can be chosen to move. -/
theorem FirstDegree.permute {j : Fin r} (C : FirstDegree l x h j) :
    ∃ e : Equiv.Perm (Fin r), (∀ i, l (e i) = l i) ∧
      (∀ i, i ∈ moving l (x ∘ e) h ↔ e i ∈ moving l x h) ∧
      j ∈ moving l (x ∘ e) h ∧ FirstDegree l (x ∘ e) h j := by
  obtain ⟨i, hi, he⟩ := C.occurs
  let e := Equiv.swap i j
  have hl (k) : l (e k) = l k := by
    by_cases hki : k = i
    · subst k; simpa [e] using he.symm
    by_cases hkj : k = j
    · subst k; simpa [e] using he
    rw [show e k = k from Equiv.swap_apply_of_ne_of_ne hki hkj]
  have eq (k) : k ∈ moving l (x ∘ e) h ↔ e k ∈ moving l x h := by
    rw [mem_moving, mem_moving, hl, Function.comp_apply]
  have hj := (eq j).mpr (by simpa [e] using hi)
  refine ⟨e, hl, eq, hj, ⟨j, hj, rfl⟩, ?_, C.first⟩
  intro a ha
  exact (C.least (e a) ((eq a).mp ha)).trans_eq (hl a)

namespace Planes

variable (D : Planes m l x h) {i j : Fin r}

include D

theorem fixed (hi : i ∉ moving l x h) : x i ≤ centre (l i) - h := by
  rcases le_abs.mp (D.endpoints i) with h₁ | h₁
  · linarith
  exact (hi ((mem_moving i).mpr (by linarith))).elim

theorem half_moves (hi : l i = 2) : i ∈ moving l x h := by
  by_contra hn
  have a := D.fixed hn
  norm_num [centre, hi] at a
  linarith [D.nonneg i, D.short]

theorem choose (hne : (moving l x h).Nonempty) :
    ∃ j, FirstDegree l x h j := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ l hne
  let B := Finset.univ.filter fun k ↦ l k = l i
  have hb : B.Nonempty := ⟨i, by simp [B]⟩
  let j := B.min' hb
  have he : l j = l i := (Finset.mem_filter.mp (B.min'_mem hb)).2
  refine ⟨j, ⟨i, hi, he.symm⟩, fun k hk ↦ he.trans_le (hmin k hk), ?_⟩
  intro k hk
  exact (D.ordered hk.le).lt_of_ne fun he' ↦ hk.not_ge (B.min'_le k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.symm.trans he⟩))

theorem permute (e : Equiv.Perm (Fin r)) (he : ∀ i, l (e i) = l i) :
    Planes m l (x ∘ e) h :=
  ⟨D.ordered, D.degrees, fun i ↦ D.nonneg (e i), D.short,
    fun i ↦ by simpa only [he, Function.comp_apply] using D.endpoints (e i)⟩

/-- Both orientations of an active exchange and the two-plane end lie
strictly beyond their transition constants for every nonnegative v. -/
theorem strict (hi : i ∈ moving l x h) (hj : j ∉ moving l x h)
    {v : ℝ} (hv : 0 ≤ v) :
    ((l i : ℝ) - l j + 2) / 2 < x i + v - x j ∧
    ((l i : ℝ) - l j + 2) / 2 < x i + v + x j := by
  have a := (mem_moving i).mp hi
  have b := D.fixed hj
  unfold centre at a b
  constructor <;> linarith [D.short, D.nonneg j]

theorem end_strict (hi : i ∈ moving l x h) {v : ℝ} (hv : 0 ≤ v) :
    (l i : ℝ) / 2 < x i + v := by
  have a := (mem_moving i).mp hi
  unfold centre at a
  linarith [D.short]

theorem sum_strict (hi : i ∈ moving l x h) (j : Fin r)
    {v : ℝ} (hv : 0 ≤ v) : 1 < x i + v + (x j + v) := by
  have hs : (2 : ℝ) ≤ l i := by exact_mod_cast (D.degrees i).1
  linarith [D.end_strict hi hv, D.nonneg j]

/-- A sorting inversion, including equality, necessarily has the larger
degree on the fixed plane. -/
theorem inversion (hi : i ∈ moving l x h) (hj : j ∉ moving l x h)
    {v : ℝ} (hv : 0 ≤ v) (hinv : x i + v ≤ x j) : l i < l j := by
  have ht := (D.strict hi hj hv).1
  exact_mod_cast (show (l i : ℝ) < l j by linarith)

theorem moving_nonzero (hi : i ∈ moving l x h) {v : ℝ} (hv : 0 ≤ v) :
    0 < x i + v :=
  lt_of_le_of_lt (by positivity) (D.end_strict hi hv)

end Planes
end ClassicalFPP.SectionSeven

import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenPlanes

/-! The real Cartan with one conjugate pair for each real two-plane.
We use the ordered eigenlines, before passing to absolute values in
the orthogonal Weyl group. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven.PlaneCartan

variable {ι : Type}

/-- The two eigenlines of the complexification of a real rotation. -/
abbrev Axis (ι : Type) := ι × Bool

def conjugate (a : Axis ι) : Axis ι := (a.1, !a.2)

def compact (t : ι → ℝ) (a : Axis ι) : ℝ := if a.2 then t a.1 else -t a.1

def split (x : ι → ℝ) (a : Axis ι) : ℝ := x a.1

def parameter (l : ι → ℕ) (x : ι → ℝ) (a : Axis ι) : ℝ :=
  split x a + compact (fun i ↦ centre (l i)) a

@[simp] theorem parameter_pair (l : ι → ℕ) (x : ι → ℝ) (i : ι) :
    parameter l x (i,true) - parameter l x (i,false) = (l i : ℝ) - 1 := by
  simp only [parameter, split, compact, centre, Bool.false_eq_true, ↓reduceIte]
  ring

@[simp] theorem parameter_sum (l : ι → ℕ) (x : ι → ℝ) (i : ι) :
    parameter l x (i,true) + parameter l x (i,false) = 2 * x i := by
  simp only [parameter, split, compact, Bool.false_eq_true, ↓reduceIte]
  ring

/-- A root is real when its restriction to the compact Cartan vanishes. -/
theorem compact_separates {a b : Axis ι} (h : ∀ t, compact t a = compact t b) : a = b := by
  classical
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,u⟩
  by_cases e : i = j
  · subst j
    have he := h (fun _ ↦ 1)
    cases s <;> cases u <;> first | rfl | norm_num [compact] at he
  have he := h (fun k ↦ if k = i then 1 else 0)
  cases s <;> cases u <;> norm_num [compact, Ne.symm e] at he

/-- Vanishing on the split Cartan characterizes the imaginary differences. -/
theorem imaginary_iff {a b : Axis ι} (hne : a ≠ b) :
    (∀ x, split x a = split x b) ↔ b = conjugate a := by
  refine ⟨fun h ↦ ?_, fun h x ↦ by rw [h]; rfl⟩
  have e : a.1 = b.1 := by
    by_contra H
    have := h (fun i ↦ if i = a.1 then 1 else 0)
    simp [split, Ne.symm H] at this
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,u⟩
  change i = j at e
  subst j
  cases s <;> cases u <;> simp_all [conjugate]

/-- On a product of general linear blocks, the positive imaginary roots
are oriented by the first eigenline. There are no real roots, even when
several blocks have the same degree or the same split exponent. -/
theorem linear_roots {δ : Type} (blocks : ι → δ) (l : ι → ℕ)
    (hl : ∀ i, 2 ≤ l i) (x : ι → ℝ) (a b : Axis ι)
    (_hb : blocks a.1 = blocks b.1) (hne : a ≠ b) :
    (¬ ∀ t, compact t a = compact t b) ∧
    ((∀ z, split z a = split z b) → a.2 = true →
      0 < parameter l x a - parameter l x b) := by
  refine ⟨fun h ↦ hne (compact_separates h), fun h ha ↦ ?_⟩
  rw [(imaginary_iff hne).mp h]
  rcases a with ⟨i,s⟩
  change s = true at ha
  subst s
  change 0 < parameter l x (i,true) - parameter l x (i,false)
  rw [parameter_pair]
  have h₂ : (2 : ℝ) ≤ l i := by exact_mod_cast hl i
  linarith

/-- The half sum of the positive imaginary roots has angular weight
one on every plane. The level-one character thus has angular weight
one less than the least circle degree. -/
def angular (l : ι → ℕ) (i : ι) : ℤ := (l i : ℤ) - 1

theorem angular_pair (l : ι → ℕ) (x : ι → ℝ) (i : ι) :
    parameter l x (i,true) - parameter l x (i,false) = (angular l i : ℝ) ∧
    angular l i + 1 = (l i : ℤ) := by
  simp [angular]

/-- The absolute spin parameters differ from the linear ones by
reflection of the second eigenline. -/
theorem orthogonal_pair (l : ι → ℕ) (x : ι → ℝ) (i : ι) :
    (parameter l x (i,true), -parameter l x (i,false)) =
      (centre (l i) + x i, centre (l i) - x i) := by
  simp [parameter, split, compact]
  constructor <;> ring

theorem compact_conjugate (t : ι → ℝ) (a : Axis ι) :
    compact t (conjugate a) = -compact t a := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [compact, conjugate]

/-- The only additional real roots from two plane coordinates in type B
are sums within a conjugate pair. Their values are twice the exponents. -/
theorem real_sum_iff (a b : Axis ι) :
    (∀ t, compact t a + compact t b = 0) ↔ b = conjugate a := by
  constructor
  · intro e
    apply compact_separates
    intro t
    rw [compact_conjugate]
    linarith [e t]
  · rintro rfl t
    simp [compact_conjugate]

theorem real_sum (l : ι → ℕ) (x : ι → ℝ) {a b : Axis ι}
    (e : ∀ t, compact t a + compact t b = 0) :
    parameter l x a + parameter l x b = 2 * x a.1 := by
  rw [(real_sum_iff a b).mp e]
  simp only [parameter, compact_conjugate]
  change x a.1 + _ + (x a.1 + _) = _
  ring

theorem no_real_short (a : Axis ι) : ¬ ∀ t, compact t a = 0 := by
  intro h
  have := h (fun _ ↦ 1)
  rcases a with ⟨i,b⟩
  cases b <;> norm_num [compact] at this

end ClassicalFPP.SectionSeven.PlaneCartan

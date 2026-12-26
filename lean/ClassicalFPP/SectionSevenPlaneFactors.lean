import ClassicalFPP.SectionSevenExchangeMap
import ClassicalFPP.SectionSevenLocalTypes

/-! The complementary factors and the sorting factors in the
exceptional deformation. The degree order need not be the order of
the moving exponents. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionSeven

variable {r m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h v u : ℝ} {j i t : Fin r}
    {D : LocalOperator}

/-- The possible parameters on an exchange involving a moving
plane. In the first two cases the fixed plane may be reflected. -/
inductive ExchangeParameter (l : Fin r → ℕ) (x : Fin r → ℝ) (h v : ℝ) (i t : Fin r) :
    ℝ → Prop
  | left (hi : i ∈ moving l x h) (ht : t ∉ moving l x h)
      {u : ℝ} (eq : u = x i + v - x t ∨ u = x i + v + x t) :
      ExchangeParameter l x h v i t u
  | right (hi : i ∉ moving l x h) (ht : t ∈ moving l x h)
      {u : ℝ} (eq : u = x t + v - x i ∨ u = x t + v + x i) :
      ExchangeParameter l x h v i t u
  | both (hi : i ∈ moving l x h) (ht : t ∈ moving l x h) :
      ExchangeParameter l x h v i t (x i + v + (x t + v))

namespace ExchangeParameter

theorem moving_plane (p : ExchangeParameter l x h v i t u) :
    i ∈ moving l x h ∨ t ∈ moving l x h := by
  cases p <;> tauto

theorem strict (P : Planes m l x h) (hv : 0 ≤ v) (p : ExchangeParameter l x h v i t u)
    (he : t ∈ moving l x h → l t = l i) : ((l i : ℝ) - l t + 2) / 2 < u := by
  cases p with
  | left hi ht eq =>
    rcases eq with rfl | rfl
    · exact (P.strict hi ht hv).1
    exact (P.strict hi ht hv).2
  | right hi ht eq =>
    obtain ⟨h₁, h₂⟩ := P.strict ht hi hv
    rw [he ht] at h₁ h₂ ⊢
    rcases eq with rfl | rfl <;> assumption
  | both hi ht =>
    rw [he ht]
    linarith [P.sum_strict hi t hv]

end ExchangeParameter

/-- A local branch on either of the two global compact types.
Only the lowest branch is normalized. The comparison on an adjacent
branch is the projected intertwining equation. -/
structure ExchangeBranch (l : Fin r → ℕ) (j i t : Fin r) (D : LocalOperator)
    (A B : ℤ) : Prop where
  occurs : ExchangeOccurs l ∅ i t A B ∨ ExchangeOccurs l {j} i t A B
  lowest : Initial l i t A B → D.Normalized
  next : Adjacent l i t A B → Nonempty (D.Exchange (l i) (l t))

structure EndBranch (l : Fin r → ℕ) (j i : Fin r) (D : LocalOperator) (w : ℤ) : Prop where
  occurs : EndOccurs l ∅ i w ∨ EndOccurs l {j} i w
  lowest : |w| = 2 * (l i : ℤ) - 1 → D.Normalized
  next : |w| = 2 * (l i : ℤ) + 1 → Nonempty (D.PlaneEnd (l i))

variable (P : Planes m l x h) (J : FirstDegree l x h j) (hv : 0 ≤ v)
include P J hv

theorem ExchangeBranch.regular {A B : ℤ} (E : ExchangeBranch l j i t D A B)
    (p : ExchangeParameter l x h v i t u) : D.Regular u := by
  rcases E.occurs with O | O
  · exact (E.lowest (O.source P)).regular u
  rcases O.active P J p.moving_plane with h₀ | ⟨ad, eq, ht⟩
  · exact (E.lowest h₀).regular u
  obtain ⟨T⟩ := E.next ad
  have hle : (l t : ℝ) ≤ l i := by exact_mod_cast O.ordered
  exact (T.transition (P.degrees t).1).regular (by linarith)
    (p.strict P hv fun a ↦ (ht a).trans eq.symm)

theorem EndBranch.regular {w : ℤ} (E : EndBranch l j i D w) (hi : i ∈ moving l x h) :
    D.Regular (x i + v) := by
  rcases E.occurs with O | O
  · exact (E.lowest (O.source P)).regular _
  rcases O.active P J hi with h₀ | ⟨ad, _⟩
  · exact (E.lowest h₀).regular _
  obtain ⟨T⟩ := E.next ad
  exact T.transition.regular (by positivity) (P.end_strict hi hv)

omit P J hv in
/-- The rank-one factors outside the fixed intermediate Levi. -/
inductive PlaneFactor (l : Fin r → ℕ) (x : Fin r → ℝ) (h : ℝ) (j : Fin r) (v : ℝ)
    (D : LocalOperator) : ℝ → Prop
  | exchange {i t : Fin r} {u : ℝ} {A B : ℤ} (p : ExchangeParameter l x h v i t u)
      (E : ExchangeBranch l j i t D A B) : PlaneFactor l x h j v D u
  | short {i : Fin r} {w : ℤ} (hi : i ∈ moving l x h)
      (E : EndBranch l j i D w) : PlaneFactor l x h j v D (x i + v)

theorem PlaneFactor.regular (F : PlaneFactor l x h j v D u) : D.Regular u := by
  cases F with
  | exchange p E => exact E.regular P J hv p
  | short hi E => exact E.regular P J hv hi

omit P J hv in
/-- A transposition into either order, including the wall itself. -/
def Inversion (l : Fin r → ℕ) (x : Fin r → ℝ) (h : ℝ) (j : Fin r) (v : ℝ)
    (D : LocalOperator) (u : ℝ) : Prop :=
  ∃ i t A B, i ∉ moving l x h ∧ t ∈ moving l x h ∧ x t + v ≤ x i ∧
    (u = x t + v - x i ∨ u = x i - (x t + v)) ∧
    (ExchangeOccurs l ∅ i t A B ∨ ExchangeOccurs l {j} i t A B) ∧
    (Initial l i t A B → D.Normalized)

theorem Inversion.normalized (F : Inversion l x h j v D u) : D.Normalized := by
  obtain ⟨i, t, A, B, hi, ht, inv, _, occ, hn⟩ := F
  exact hn (occ.elim (fun O ↦ O.source P) (fun O ↦ O.sorting P J hi ht hv inv))

end ClassicalFPP.SectionSeven

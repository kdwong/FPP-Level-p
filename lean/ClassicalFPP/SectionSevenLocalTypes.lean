import ClassicalFPP.SectionSevenAxis
import ClassicalFPP.SectionSevenBranching
import ClassicalFPP.SectionSevenPlanes

/-! The local types on the two global compact spaces. We keep the
two signs of the second exchange weight and of the end weight. -/

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionSeven

variable {r m : ℕ} {l : Fin r → ℕ} {J : Finset (Fin r)} {i t j : Fin r}
    {A B w : ℤ} {x : Fin r → ℝ} {h : ℝ}

/-- The two local torus weights of a contributing compact type.
One is its extremal weight times spectator fibre weights. The other
is a fibre weight in the two SU(2) strings of that type. -/
structure ExchangeOccurs (l : Fin r → ℕ) (J : Finset (Fin r)) (i t : Fin r)
    (A B : ℤ) : Prop where
  distinct : i ≠ t
  ordered : l t ≤ l i
  extremal : ∃ z, Nonempty (PairedWeight l J z) ∧ |z i| = A ∧ |z t| = |B| ∧
    ∀ a, a ≠ i → a ≠ t → (l a : ℤ) ≤ |z a|
  fibre : ∃ p q, ExchangeWeight A B p q ∧
    ∃ u v : ℕ, |p| = (l i : ℤ) + 2 * u ∧ |q| = (l t : ℤ) + 2 * v

/-- At the end w is twice the weight on the even circle. The spin
factor contains both half weights on the paired odd circle. -/
structure EndOccurs (l : Fin r → ℕ) (J : Finset (Fin r)) (i : Fin r) (w : ℤ) : Prop where
  extremal : ∃ z, Nonempty (PairedWeight l J z) ∧ 2 * |z i| = |w| + 1 ∧
    ∀ a, a ≠ i → (l a : ℤ) ≤ |z a|
  fibre : ∃ (σ : ℤ) (u : ℕ), |σ| = 1 ∧ |w + σ| = 2 * ((l i : ℤ) + 2 * u)

def Initial (l : Fin r → ℕ) (i t : Fin r) (A B : ℤ) : Prop :=
  A = l i ∧ |B| = l t

def Adjacent (l : Fin r → ℕ) (i t : Fin r) (A B : ℤ) : Prop :=
  A = (l i : ℤ) + 1 ∧ |B| = (l t : ℤ) - 1

namespace ExchangeOccurs
variable (D : Planes m l x h)

theorem lower (O : ExchangeOccurs l J i t A B) :
    (l i : ℤ) ≤ A ∧ (l i : ℤ) + l t ≤ A + |B| ∧
      (A + |B| - l i - l t) % 2 = 0 := by
  obtain ⟨p, q, hpq, u, v, hp, hq⟩ := O.fibre
  obtain ⟨_, _, _, _⟩ := exchange_weights hpq
  omega

include D in
theorem upper (O : ExchangeOccurs l J i t A B) :
    A + |B| ≤ (l i : ℤ) + l t + allowance J r ∧
    ∃ k : Fin r, l k = l i ∧ A ≤ l i + allowance J (k.val + 1) := by
  obtain ⟨z, ⟨P⟩, hi, ht, other⟩ := O.extremal
  have bound := P.polytope (fun i ↦ (D.degrees i).1)
  rw [← hi, ← ht]
  refine ⟨bound.pair i t O.distinct other, bound.axis D.ordered i ?_⟩
  intro a ha
  have := O.ordered
  exact other a (by rintro rfl; omega) (by rintro rfl; omega)

include D in
theorem source (O : ExchangeOccurs l ∅ i t A B) : Initial l i t A B := by
  obtain ⟨h₁, _, _, h₂⟩ := O.upper D
  simp only [allowance_empty] at h₁ h₂
  obtain ⟨_, _, _⟩ := O.lower
  unfold Initial
  omega

include D in
theorem target (O : ExchangeOccurs l {j} i t A B) :
    Initial l i t A B ∨ (Adjacent l i t A B ∧ l i ≤ l j) := by
  obtain ⟨h₁, k, hk, h₂⟩ := O.upper D
  rw [allowance_singleton, if_pos j.isLt] at h₁
  rw [allowance_singleton] at h₂
  obtain ⟨_, _, _⟩ := O.lower
  unfold Initial Adjacent
  split at h₂
  · rename_i hj
    have hl := D.ordered (show j ≤ k by omega)
    omega
  omega

include D in
/-- The extra type can occur on an active exchange only at the least
moving degree. If both planes move, both degrees are this degree. -/
theorem active (O : ExchangeOccurs l {j} i t A B) (J₀ : FirstDegree l x h j)
    (active : i ∈ moving l x h ∨ t ∈ moving l x h) :
    Initial l i t A B ∨ (Adjacent l i t A B ∧ l i = l j ∧
      (t ∈ moving l x h → l t = l j)) := by
  rcases O.target D with h | ⟨ad, le⟩
  · exact .inl h
  have ge : l j ≤ l i := active.elim (J₀.least i) (fun ht ↦ (J₀.least t ht).trans O.ordered)
  exact .inr ⟨ad, le.antisymm ge, fun ht ↦ (O.ordered.trans le).antisymm (J₀.least t ht)⟩

include D in
theorem sorting (O : ExchangeOccurs l {j} i t A B) (J₀ : FirstDegree l x h j)
    (hi : i ∉ moving l x h) (ht : t ∈ moving l x h) {v : ℝ} (hv : 0 ≤ v)
    (hinv : x t + v ≤ x i) : Initial l i t A B := by
  exact (O.target D).resolve_right fun h' ↦
    (D.inversion ht hi hv hinv).not_ge (h'.2.trans (J₀.least t ht))

end ExchangeOccurs

namespace EndOccurs
variable (D : Planes m l x h)

theorem lower (O : EndOccurs l J i w) : 2 * (l i : ℤ) - 1 ≤ |w| := by
  obtain ⟨σ, u, hs, he⟩ := O.fibre
  have := abs_add_le w σ
  omega

include D in
theorem source (O : EndOccurs l ∅ i w) : |w| = 2 * (l i : ℤ) - 1 := by
  obtain ⟨z, ⟨P⟩, eq, other⟩ := O.extremal
  have upper := (P.polytope (fun i ↦ (D.degrees i).1)).lowest_axis D.ordered i
    (fun a ha ↦ other a (by rintro rfl; omega))
  have := O.lower
  omega

include D in
theorem target (O : EndOccurs l {j} i w) :
    |w| = 2 * (l i : ℤ) - 1 ∨ (|w| = 2 * (l i : ℤ) + 1 ∧ l i ≤ l j) := by
  obtain ⟨z, ⟨P⟩, eq, other⟩ := O.extremal
  have upper := (P.polytope (fun i ↦ (D.degrees i).1)).raised_axis D.ordered i
    (fun a ha ↦ other a (by rintro rfl; omega))
  have := O.lower
  split at upper <;> omega

include D in
theorem active (O : EndOccurs l {j} i w) (J₀ : FirstDegree l x h j)
    (hi : i ∈ moving l x h) :
    |w| = 2 * (l i : ℤ) - 1 ∨ (|w| = 2 * (l i : ℤ) + 1 ∧ l i = l j) := by
  exact (O.target D).imp_right fun ⟨hw, le⟩ ↦ ⟨hw, le.antisymm (J₀.least i hi)⟩

end EndOccurs
end ClassicalFPP.SectionSeven

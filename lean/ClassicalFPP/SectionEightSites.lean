import SharedGK.Modules.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The integral and half-integral shifted weights of the quaternionic orthogonal groups. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight

/-- Twice the signed coordinates of $\mu+2\rho_c$. The common parity
distinguishes integral and genuinely half-integral weights. -/
structure Sites (ι : Type*) where
  val : ι → ℤ
  spacing {i j} : i ≠ j → val i + 4 ≤ val j ∨ val j + 4 ≤ val i
  parity (i j) : val i % 2 = val j % 2

namespace Sites
variable {ι : Type*} {n : ℕ}

/-- The input $m_i=2\mu_i$ uses indices starting at zero. -/
def ofWeight (m : Fin n → ℤ) (hm : Antitone m) (hp : ∀ i j, m i % 2 = m j % 2) :
    Sites (Fin n) where
  val i := m i + 2 * (n : ℤ) - 2 - 4 * i.val
  spacing := by
    intro i j h
    rcases lt_or_gt_of_ne h with hij|hij
    · have := hm hij.le
      have : i.val < j.val := hij
      omega
    · have := hm hij.le
      have : j.val < i.val := hij
      omega
  parity := by intro i j; have := hp i j; omega

variable (S : Sites ι)

theorem injective : Function.Injective S.val := by
  intro i j he
  by_contra h
  have := S.spacing h
  omega

def radius (i : ι) := |S.val i|

theorem sign (i : ι) : S.val i = S.radius i ∨ S.val i = -S.radius i := by
  unfold radius
  rcases le_total 0 (S.val i) with h|h
  · exact Or.inl (abs_of_nonneg h).symm
  · exact Or.inr (by rw [abs_of_nonpos h, neg_neg])

theorem radius_nonneg (i : ι) : 0 ≤ S.radius i := abs_nonneg _

theorem radius_parity (i j : ι) : S.radius i % 2 = S.radius j % 2 := by
  have := S.parity i j
  rcases S.sign i with h|h <;> rcases S.sign j with h'|h' <;> omega

theorem two_step {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : S.radius i ≤ S.radius j) (h' : S.radius j ≤ S.radius k) :
    S.radius i + 4 ≤ S.radius k := by
  have a := S.spacing hij
  have b := S.spacing hik
  have c := S.spacing hjk
  rcases S.sign i with hi|hi <;> rcases S.sign j with hj|hj <;>
    rcases S.sign k with hk|hk <;> omega

theorem zero_separated {i j : ι} (h : S.val i = 0) (hij : i ≠ j) : 4 ≤ S.radius j := by
  have := S.spacing hij
  have := S.radius_nonneg j
  rcases S.sign j with he|he <;> omega

theorem repeated {i j : ι} (h : S.radius i = S.radius j) (hij : i ≠ j) :
    S.val j = -S.val i ∧ 2 ≤ S.radius i := by
  have := S.spacing hij
  have := S.radius_nonneg i
  rcases S.sign i with hi|hi <;> rcases S.sign j with hj|hj <;> omega

/-- The total occupancy of a signed interval follows from spacing by four
on the doubled lattice. -/
theorem interval_bound (I : Finset ι) (a b : ℤ) (hab : a ≤ b)
    (h : ∀ i ∈ I, a ≤ S.val i ∧ S.val i ≤ b) :
    4 * (I.card : ℤ) ≤ b - a + 4 := by
  let f (i : ι) := (S.val i - a) / 4
  have hi : Set.InjOn f I := by
    intro i hi j hj he
    by_contra hne
    have := S.spacing hne
    dsimp only [f] at he
    omega
  have hs : I.image f ⊆ Finset.Icc (0 : ℤ) ((b-a)/4) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have := h i hi
    rw [Finset.mem_Icc]
    unfold f
    omega
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi, Int.card_Icc] at hc
  omega

end Sites
end ClassicalFPP.SectionEight

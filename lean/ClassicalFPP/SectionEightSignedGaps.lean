import ClassicalFPP.SectionEightSignedOrder
import ClassicalFPP.SectionEightTransitions

/-! Strict descents among the signed moving exponents. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionNine
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "E" => Fin n
local notation "l" => Fin.last n

def speed (S : Set I) (i : I) : ℝ := if i ∈ S then 1 else 0

theorem speed_nonneg (S : Set I) (i : I) : 0 ≤ speed S i := by
  unfold speed
  split <;> norm_num

namespace Signed
variable {x : Fin (n+1) → ℝ} {S : Set (Fin (n+1))} {δ t : ℝ}

theorem speed_anti (hm : Moving x δ t S) (hx : Antitone x) : Antitone (speed S) := by
  intro i j hij
  unfold speed
  split_ifs with hj hi hi
  · exact le_rfl
  · linarith [hx hij,hm.difference j i hj hi]
  · norm_num
  exact le_rfl

theorem act_mono {f : I → ℝ} (h : Antitone f) (hn : ∀ i, 0 ≤ f i)
    (w : Signed n) (i j : I) (hij : act w label i ≤ act w label j) :
    act w f i ≤ act w f j := by
  have ha := label_pos (w.1 i)
  have hb := label_pos (w.1 j)
  have hi := hn (w.1 i)
  have hj := hn (w.1 j)
  unfold act at hij ⊢
  cases a : w.2 i <;> cases b : w.2 j <;>
    simp only [a,b,Bool.false_eq_true,if_false,if_true,neg_le_neg_iff] at hij ⊢
  · exact h (label_strict.le_iff_ge.mp hij)
  · linarith
  · linarith
  exact h (label_strict.le_iff_ge.mp hij)

theorem act_last {f : I → ℝ} (hn : ∀ i, 0 ≤ f i) (w : Signed n)
    (h : 0 ≤ act w label l) : 0 ≤ act w f l := by
  have := label_pos (w.1 l)
  unfold act at h ⊢
  cases a : w.2 l <;> simp only [a,Bool.false_eq_true,if_false,if_true] at h ⊢
  · exact hn _
  linarith

theorem act_last_nonpos {f : I → ℝ} (hn : ∀ i, 0 ≤ f i) (w : Signed n)
    (h : act w label l < 0) : act w f l ≤ 0 := by
  have := label_pos (w.1 l)
  unfold act at h ⊢
  cases a : w.2 l <;> simp only [a,Bool.false_eq_true,if_false,if_true] at h ⊢
  · linarith
  exact neg_nonpos_of_nonneg (hn _)

theorem adjacent_fix {f : I → ℝ} (i : E) (h : f i.succ = f i.castSucc) :
    f ∘ adjacent i = f := by
  funext j
  rcases eq_or_ne j i.castSucc with rfl | hj
  · simp [adjacent,h]
  rcases eq_or_ne j i.succ with rfl | hj'
  · simp [adjacent,h]
  exact congrArg f (Equiv.swap_apply_of_ne_of_ne hj hj')

theorem change_fix {f : I → ℝ} (h : f l = 0) : lastChange f = f := by
  funext j
  by_cases hj : j = l <;> simp [lastChange,hj,h]

theorem swap_gap (hm : Moving x δ t S) (w : Signed n) (i : E)
    (h : act w (speed S) i.castSucc < act w (speed S) i.succ) :
    2 < act w x i.succ - act w x i.castSucc := by
  have hne : w.1 i.castSucc ≠ w.1 i.succ := w.1.injective.ne Fin.castSucc_lt_succ.ne
  generalize ha : w.1 i.castSucc = a at hne
  generalize hb : w.1 i.succ = b at hne
  simp only [act,speed,ha,hb] at h ⊢
  cases u : w.2 i.castSucc <;> cases v : w.2 i.succ <;>
    simp only [u,v,Bool.false_eq_true,if_false,if_true] at h ⊢
  · by_cases h₁ : a ∈ S <;> by_cases h₂ : b ∈ S <;> norm_num [h₁,h₂] at h
    exact hm.difference b a h₂ h₁
  · by_cases h₁ : a ∈ S <;> by_cases h₂ : b ∈ S <;> norm_num [h₁,h₂] at h
  · by_cases h₁ : a ∈ S
    · linarith [hm.sum a b h₁ hne]
    by_cases h₂ : b ∈ S
    · linarith [hm.sum b a h₂ hne.symm]
    simp [h₁,h₂] at h
  by_cases h₁ : a ∈ S <;> by_cases h₂ : b ∈ S <;> norm_num [h₁,h₂] at h
  linarith [hm.difference a b h₁ h₂]

theorem last_gap (hm : Moving x δ t S) (w : Signed n)
    (h : act w (speed S) l < 0) :
    1/2 + δ - |t| < -act w x l := by
  cases a : w.2 l <;> simp only [act,a,Bool.false_eq_true,if_false,if_true,neg_neg] at h ⊢
  · linarith [speed_nonneg S (w.1 l)]
  have hi : w.1 l ∈ S := by
    by_contra hi
    simp [speed,hi] at h
  exact hm.last _ hi

end Signed
end ClassicalFPP.SectionEight

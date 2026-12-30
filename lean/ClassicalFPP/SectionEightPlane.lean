import ClassicalFPP.SectionEightSignedFactorization

/-! Area coordinates. The two anti-invariant lines of the simple reflections. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionNine
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "E" => Fin n
local notation "l" => Fin.last n
open Signed RankOneTransition
variable {x : Fin (n+1) → ℝ} {S : Set (Fin (n+1))} {δ t c : ℝ}

def plane (i : I) : I → ℝ := fun j ↦ if j = i then 1 else 0

def pairReflection (i : E) : Module.End ℝ (I → ℝ) where
  toFun f := f ∘ adjacent i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def endReflection : Module.End ℝ (I → ℝ) where
  toFun := lastChange
  map_add' f g := by
    funext j
    by_cases hj : j = l <;> simp [lastChange,hj,add_comm]
  map_smul' a f := by
    funext j
    by_cases hj : j = l <;> simp [lastChange,hj]

theorem pairReflection_twice (i : E) : Function.Involutive (pairReflection i) := by
  intro f
  funext j
  exact congrArg f (adjacent_involutive i j)

theorem endReflection_twice : Function.Involutive (endReflection (n := n)) := lastChange_twice

theorem pair_anti (i : E) (f : I → ℝ) (h : pairReflection i f = -f) :
    f = f i.castSucc • (plane i.castSucc - plane i.succ) := by
  have he (j) : f (adjacent i j) = -f j := congrFun h j
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  funext j
  rcases eq_or_ne j i.castSucc with rfl | hj
  · simp [plane,hne]
  rcases eq_or_ne j i.succ with rfl | hk
  · simpa [plane,adjacent,hne.symm] using he i.castSucc
  have h₀ := he j
  rw [adjacent,Equiv.swap_apply_of_ne_of_ne hj hk] at h₀
  simp [plane,hj,hk,show f j = 0 by linarith]

theorem end_anti (f : I → ℝ) (h : endReflection f = -f) : f = f l • plane l := by
  funext j
  by_cases hj : j = l
  · simp [plane,hj]
  have he : lastChange f j = -f j := congrFun h j
  rw [lastChange,if_neg hj] at he
  simp [plane,hj,show f j = 0 by linarith]

def ray (x : I → ℝ) (S : Set I) (s : ℝ) (j : I) := x j + speed S j * s

theorem ray_order (hx : Antitone x) (hz : Antitone (speed S)) {s : ℝ} (hs : 0 ≤ s) :
    Antitone (ray x S s) :=
  fun _ _ hi ↦ add_le_add (hx hi) (mul_le_mul_of_nonneg_right (hz hi) hs)

theorem ray_nonneg (hx : ∀ j, 0 ≤ x j) (S : Set I) {s : ℝ} (hs : 0 ≤ s) (j : I) :
    0 ≤ ray x S s j := add_nonneg (hx j) (mul_nonneg (speed_nonneg S j) hs)

theorem ray_zero (x : I → ℝ) (S : Set I) : ray x S 0 = x := by
  funext j
  simp [ray]

theorem act_ray (w : Signed n) (x : I → ℝ) (S : Set I) (s : ℝ) (j : I) :
    act w (ray x S s) j = act w x j + act w (speed S) j * s := by
  cases he : w.2 j <;> simp [act,ray,he,add_comm]

end ClassicalFPP.SectionEight

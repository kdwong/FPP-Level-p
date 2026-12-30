import ClassicalFPP.SectionNineOrdering

/-! Signed permutations of reduced-norm exponents and their simple reflections. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionNine
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "E" => Fin n
local notation "l" => Fin.last n

abbrev Signed (n : ℕ) := Equiv.Perm (Fin (n+1)) × (Fin (n+1) → Bool)

namespace Signed

def act (w : Signed n) (f : I → ℝ) (j : I) := if w.2 j then -f (w.1 j) else f (w.1 j)
def swap (w : Signed n) (i : E) : Signed n := ((adjacent i).trans w.1, w.2 ∘ adjacent i)
def flip (w : Signed n) : Signed n := (w.1,fun j ↦ if j = l then !(w.2 j) else w.2 j)
def neutral (n : ℕ) : Signed n := (Equiv.refl _,fun _ ↦ false)
def longest (n : ℕ) : Signed n := (Equiv.refl _,fun _ ↦ true)
def lastChange (f : I → ℝ) (j : I) : ℝ := if j = l then -f j else f j

theorem swap_act (w : Signed n) (i : E) (f : I → ℝ) :
    act (swap w i) f = act w f ∘ adjacent i := rfl

theorem flip_act (w : Signed n) (f : I → ℝ) :
    act (flip w) f = lastChange (act w f) := by
  funext j
  by_cases hj : j = l <;> cases he : w.2 j <;> simp [act,flip,lastChange,hj] at * <;> simp [he]

theorem lastChange_twice (f : I → ℝ) : lastChange (lastChange f) = f := by
  funext j
  simp only [lastChange]
  split <;> simp

theorem neutral_act (f : I → ℝ) : act (neutral n) f = f := rfl
theorem longest_act (f : I → ℝ) : act (longest n) f = -f := rfl

/-- It suffices to start with the stabilizer of a decreasing nonnegative
list and cross only strict inequalities of that list. -/
theorem induction (f : I → ℝ) (hf : Antitone f) (hn : ∀ i, 0 ≤ f i)
    (p : Signed n → Prop)
    (hbase : ∀ w, act w f = f → p w)
    (hs : ∀ w (i : E), act w f i.castSucc < act w f i.succ → p (swap w i) → p w)
    (he : ∀ w, act w f l < 0 → p (flip w) → p w) (τ : Signed n) : p τ := by
  by_contra ht
  let bad := Finset.univ.filter fun w ↦ ¬ p w
  have hne : bad.Nonempty := ⟨τ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  obtain ⟨w,hw,hm⟩ := Finset.exists_max_image bad (fun w ↦ toLex (act w f)) hne
  have hp := (Finset.mem_filter.mp hw).2
  have ha : Antitone (act w f) := by
    rw [Fin.antitone_iff_succ_le]
    intro i
    by_contra! hi
    have hx : swap w i ∈ bad := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun h ↦ hp (hs w i hi h)⟩
    apply (hm _ hx).not_gt
    refine ⟨i.castSucc,?_,?_⟩
    · intro j hj
      have hj' : j ≠ i.succ := (hj.trans Fin.castSucc_lt_succ).ne
      change act w f j = act w f (Equiv.swap i.castSucc i.succ j)
      rw [Equiv.swap_apply_of_ne_of_ne hj.ne hj']
    change act w f i.castSucc < act w f (Equiv.swap i.castSucc i.succ i.castSucc)
    rw [Equiv.swap_apply_left]
    exact hi
  have hl : 0 ≤ act w f l := by
    by_contra! hi
    have hx : flip w ∈ bad := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun h ↦ hp (he w hi h)⟩
    apply (hm _ hx).not_gt
    refine ⟨l,?_,?_⟩
    · intro j hj
      change act w f j = act (flip w) f j
      rw [flip_act,lastChange,if_neg hj.ne]
    change act w f l < act (flip w) f l
    rw [flip_act,lastChange,if_pos rfl]
    linarith
  have heq : act w f = f ∘ w.1 := by
    funext i
    have h₀ := hl.trans (ha (Fin.le_last i))
    have h₁ := hn (w.1 i)
    unfold act at h₀ ⊢
    simp only [Function.comp_apply]
    cases hs : w.2 i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h₀ ⊢ <;> linarith
  apply hp
  apply hbase
  rw [heq] at ha ⊢
  exact Tuple.unique_antitone (τ := Equiv.refl _) ha hf

def label (i : I) : ℝ := (n : ℝ) + 1 - i.val

theorem label_pos (i : I) : 0 < label i := by
  unfold label
  have h : (i.val : ℝ) < n + 1 := by exact_mod_cast i.isLt
  linarith

theorem label_strict : StrictAnti (label (n := n)) := by
  intro i j hij
  have h : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  unfold label
  linarith

theorem label_faithful (w : Signed n) (h : act w label = label) : w = neutral n := by
  have hs (i : I) : w.2 i = false ∧ w.1 i = i := by
    have hx := congrFun h i
    unfold act at hx
    cases hi : w.2 i
    · simp only [hi,Bool.false_eq_true,if_false] at hx
      exact ⟨rfl,label_strict.injective hx⟩
    rw [hi, if_pos rfl] at hx
    linarith [label_pos (w.1 i),label_pos i]
  exact Prod.ext (Equiv.ext fun i ↦ (hs i).2) (funext fun i ↦ (hs i).1)

end Signed
end ClassicalFPP.SectionEight

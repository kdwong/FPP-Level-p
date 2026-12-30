import ClassicalFPP.SectionEightAdjoint

/-! The two Bruhat factorizations on the real area coordinates. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionNine Signed RankOneTransition
variable {n : ℕ} {c : ℝ}
local notation "I" => Fin (n+1)
local notation "E" => Fin n
local notation "l" => Fin.last n

namespace Signed

def complementary (w : Signed n) : Signed n := (w.1,fun j ↦ !(w.2 j))

theorem complementary_act (w : Signed n) (x : I → ℝ) :
    act (complementary w) x = - act w x := by
  funext j
  cases h : w.2 j <;> simp [complementary,act,h]

theorem swap_complementary (w : Signed n) (i : E) :
    swap (complementary (swap w i)) i = complementary w := by
  apply Prod.ext
  · apply Equiv.ext
    intro j
    exact congrArg w.1 (adjacent_involutive i j)
  funext j
  exact congrArg (fun k ↦ !(w.2 k)) (adjacent_involutive i j)

theorem flip_complementary (w : Signed n) :
    flip (complementary (flip w)) = complementary w := by
  apply Prod.ext
  · rfl
  funext j
  by_cases h : j = l <;> simp [flip,complementary,h]

end Signed

namespace PlaneOperators
variable (F : PlaneOperators n c)

/-- The pairing is constant when a simple factor is moved from the left
to the right. No nonsingularity of a fixed factor is needed. -/
theorem complementary_pairing (hc : 0 ≤ c) (he : F.PreservesEndLine)
    (x : I → ℝ) (hx : Antitone x) (hn : ∀ j, 0 ≤ x j) (v z : I → ℝ) (w : Signed n) :
    euclidean n (F.normalized w x v) (F.normalized (complementary w) x z) =
      euclidean n v (F.normalized (longest n) x z) := by
  refine Signed.induction label label_strict.antitone (fun i ↦ (label_pos i).le)
    (fun w ↦ euclidean n (F.normalized w x v) (F.normalized (complementary w) x z) =
      euclidean n v (F.normalized (longest n) x z)) ?_ ?_ ?_ w
  · intro w hw
    rw [label_faithful w hw,F.identity x hx hn]
    rfl
  · intro w i hi ih
    have hs : act (complementary (swap w i)) label i.castSucc <
        act (complementary (swap w i)) label i.succ := by
      simpa only [complementary_act,swap_act,Pi.neg_apply,Function.comp_apply,adjacent,
        Equiv.swap_apply_left,Equiv.swap_apply_right,neg_lt_neg_iff] using hi
    have hp : act (complementary (swap w i)) x i.succ -
        act (complementary (swap w i)) x i.castSucc = act w x i.succ - act w x i.castSucc := by
      simp only [complementary_act,swap_act,Pi.neg_apply,Function.comp_apply,adjacent,
        Equiv.swap_apply_left,Equiv.swap_apply_right]
      ring
    rw [F.pair_comp w i hi x hx hn,LinearMap.comp_apply,
      F.pair_adjoint i _ (sub_nonneg.mpr (act_mono hx hn w _ _ hi.le))]
    rw [F.pair_comp _ i hs x hx hn,swap_complementary,hp,LinearMap.comp_apply] at ih
    exact ih
  intro w hi ih
  have hs : act (complementary (flip w)) label l < 0 := by
    simpa [complementary_act,flip_act,lastChange] using hi
  have hp : -act (complementary (flip w)) x l = -act w x l := by
    simp [complementary_act,flip_act,lastChange]
  rw [F.last_comp w hi x hx hn,LinearMap.comp_apply,
    F.last_adjoint hc he _ (neg_nonneg.mpr (act_last_nonpos hn w hi))]
  rw [F.last_comp _ hs x hx hn,flip_complementary,hp,LinearMap.comp_apply] at ih
  exact ih

theorem longest_adjoint (hc : 0 ≤ c) (he : F.PreservesEndLine)
    (x : I → ℝ) (hx : Antitone x) (hn : ∀ j, 0 ≤ x j) (v z : I → ℝ) :
    euclidean n (F.normalized (longest n) x v) z =
      euclidean n (F.normalized (longest n) x z) v := by
  have h := F.complementary_pairing hc he x hx hn v z (longest n)
  rw [show complementary (longest n) = neutral n from rfl,F.identity x hx hn] at h
  exact h.trans (euclidean_symm _ _)

end PlaneOperators
end ClassicalFPP.SectionEight

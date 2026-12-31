import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePrefixDirection
import AlgebraicFPP.OrthogonalPlaneSigns

/-! The sign of the last axis of a row of type D may be changed
when testing dominance. The assertion also covers the row of length one. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 2600
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix


namespace OrientedPrefix
variable {n ε k : ℕ} (s : RowSigns n ε) {V : Type} [AddCommGroup V] [Module ℂ V]

def entry (s : RowSigns n ε) (k : ℕ) (i : Fin n) : ℂ :=
  if i.val < k then if s.flip i then -1 else 1 else 0

theorem decreasing (i j : Fin n) (h : i < j) : |(entry s k j).re| ≤ (entry s k i).re := by
  have hi : s.flip i ≠ true := fun hf ↦ by have := (s.terminal i hf).2; omega
  unfold entry
  by_cases hj : j.val < k
  · rw [if_pos hj,if_pos (show i.val < k by omega),if_neg hi]
    split <;> norm_num
  rw [if_neg hj]
  split <;> simp

theorem dominant (f : Fin n → Dual ℂ V)
    {H T : V} (hp : ∀ i, 0 < (f i H).re) (hs : StrictAnti fun i ↦ (f i H).re)
    (ht : ∀ i, f i T = entry s k i)
    {γ : Dual ℂ V} (hg : γ ∈ compactRowCoordinateRoots (Fin ε) f)
    (hneg : (γ H).re < 0) : (γ T).re ≤ 0 := by
  rcases hg.2 with ⟨he,i,rfl|rfl⟩|⟨i,j,hne,rfl|rfl|rfl⟩
  · exact False.elim ((hp i).asymm hneg)
  · obtain ⟨u⟩ := he
    have hu := u.isLt
    have hi : s.flip i ≠ true := fun hf ↦ by have := (s.terminal i hf).1; omega
    rw [LinearMap.neg_apply,ht,entry,if_neg hi]
    split <;> norm_num
  · simp only [LinearMap.sub_apply,Complex.sub_re,sub_neg] at hneg
    have he : j < i := lt_of_not_ge fun h ↦ hneg.not_ge (hs.antitone h)
    rw [LinearMap.sub_apply,Complex.sub_re,sub_nonpos,ht,ht]
    exact (le_abs_self _).trans (decreasing s j i he)
  · simp only [LinearMap.add_apply,Complex.add_re] at hneg
    linarith [hp i,hp j]
  rw [LinearMap.neg_apply,LinearMap.add_apply,Complex.neg_re,Complex.add_re,neg_nonpos,ht,ht]
  rcases hne.lt_or_gt with h|h
  · linarith [(abs_le.mp (decreasing (k := k) s i j h)).1]
  linarith [(abs_le.mp (decreasing (k := k) s j i h)).1]

theorem signs {x : Fin n → ℂ} {a : Fin n → ℕ} :
    SignedSpinRow ε (fun i ↦ if s.flip i then -x i else x i) a ↔ SignedSpinRow ε x a := by
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  dsimp only
  split
  · next hf =>
    obtain ⟨hε,hi⟩ := s.terminal i hf
    rw [hε,hi]
    simp only [neg_eq_iff_eq_neg, neg_neg, true_and]
    exact or_comm
  rfl

end OrientedPrefix
#print axioms OrientedPrefix.dominant
end ClassicalFPP.SectionSeven

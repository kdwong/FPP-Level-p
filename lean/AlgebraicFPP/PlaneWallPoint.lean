import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignedWallEquation

/-! The grading on the common wall and restriction of all diagonal parameters. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSeven.SignedOrder
variable {r : ℕ} {a b : Grade r} {p q u v : Fin r ⊕ Fin r}
    {x y d : Fin r → ℝ}
local notation "Ix" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "ax" => (Sum.elim id id : Ix → Fin r)

namespace Wall

/-- A point in the relative interior of the common wall. -/
structure Point (a b : Grade r) (p q : Fin r ⊕ Fin r) (y : Fin r → ℝ) : Prop where
  adjacent : Adjacent a b
  crosses : Crosses a b p q
  left : Dominant y a
  right : Dominant y b
  equal : ∀ i j, w a.val i < w a.val j → w y i = w y j → Crosses a b i j

theorem join_value (a b : Grade r) (s t : ℝ) (p : Ix) :
    w (s • a.val + t • b.val) p = s * w a.val p + t * w b.val p := by
  cases p <;> simp <;> ring

theorem meet (ad : Adjacent a b) (h : Crosses a b p q) : ∃ y, Point a b p q y := by
  let s := w b.val p - w b.val q
  let t := w a.val q - w a.val p
  have hs : 0 < s := sub_pos.mpr h.2
  have ht : 0 < t := sub_pos.mpr h.1
  let z := s • a.val + t • b.val
  have diff (i j : Ix) :
      w z j - w z i = s * (w a.val j - w a.val i) + t * (w b.val j - w b.val i) := by
    unfold z; rw [join_value,join_value]; ring
  have eq (i j : Ix) (h' : Crosses a b i j) : w z i = w z j := by
    rw [eq_comm,← sub_eq_zero,diff,parallel ad h h',parallel ad h h']
    dsimp [s,t]; ring
  have inc (i j : Ix) (ha : w a.val i < w a.val j) (hb : w b.val i < w b.val j) :
      w z i < w z j := by
    rw [←sub_pos,diff]
    exact add_pos (mul_pos hs (sub_pos.mpr ha)) (mul_pos ht (sub_pos.mpr hb))
  refine ⟨z,ad,h,?_,?_,?_⟩
  · intro i j ha
    rcases lt_or_gt_of_ne (b.property.ne (fun e ↦ ha.ne (congrArg (w a.val) e))) with hb|hb
    · exact (inc i j ha hb).le
    exact (eq i j ⟨ha,hb⟩).le
  · intro i j hb
    rcases lt_or_gt_of_ne (a.property.ne (fun e ↦ hb.ne (congrArg (w b.val) e))) with ha|ha
    · exact (inc i j ha hb).le
    exact (eq j i ⟨ha,hb⟩).ge
  intro i j ha he
  rcases lt_or_gt_of_ne (b.property.ne (fun e ↦ ha.ne (congrArg (w a.val) e))) with hb|hb
  · exact ((inc i j ha hb).ne he).elim
  exact ⟨ha,hb⟩

namespace Point
variable (H : Point a b p q y)
include H

theorem tied : w y p = w y q := le_antisymm (H.left p q H.crosses.1)
  (H.right q p H.crosses.2)

theorem swap : Point b a q p y where
  adjacent := fun i j u v e h k ↦ by
    have h' := H.adjacent j i v u ⟨e.2,e.1⟩ ⟨h.2,h.1⟩ k
    tauto
  crosses := ⟨H.crosses.2,H.crosses.1⟩
  left := H.right
  right := H.left
  equal i j hb he := by
    rcases lt_or_gt_of_ne (a.property.ne (fun e ↦ hb.ne (congrArg (w b.val) e))) with ha|ha
    · exact (hb.not_ge (H.equal i j ha he).2.le).elim
    exact ⟨hb,ha⟩

theorem restrict (i j : Ix) (he : w y i = w y j) (ha : w a.val i < w a.val j)
    (x : Fin r → ℝ) : w x j - w x i = w x q - w x p :=
  parallel H.adjacent H.crosses (H.equal i j ha he) x

theorem fixed (h : w x p = w x q) {i j : Ix} (he : w y i = w y j) : w x i = w x j := by
  rcases lt_trichotomy (w a.val i) (w a.val j) with ha|ha|ha
  · linarith [H.restrict i j he ha x]
  · rw [a.property ha]
  linarith [H.restrict j i he.symm ha x]

theorem central (h : w x p = w x q) (i j : Spaces r)
    (he : eigenvalue y i = eigenvalue y j) : eigenvalue x i = eigenvalue x j := by
  have hn (k : Ix) (hk : w y k = 0) : w x k = 0 := by
    have e := H.fixed h (i := k) (j := k.swap) (by rw [flip,hk,neg_zero])
    rw [flip] at e
    linarith
  rcases i with _|i <;> rcases j with _|j
  · rfl
  · exact (hn j he.symm).symm
  · exact hn i he
  exact H.fixed h he

theorem refines (h : w d p < w d q) (i j : Spaces r)
    (he : eigenvalue y i = eigenvalue y j)
    (ha : eigenvalue a.val i < eigenvalue a.val j) :
    eigenvalue d i < eigenvalue d j := by
  have hh (i j : Ix) (he : w y i = w y j) (ha : w a.val i < w a.val j) : w d i < w d j := by
    linarith [H.restrict i j he ha d]
  rcases i with _|i <;> rcases j with _|j
  · exact (lt_irrefl _ ha).elim
  · change 0 = w y j at he
    change 0 < w a.val j at ha
    have e := hh j.swap j (by rw [flip,← he,neg_zero]) (by rw [flip]; linarith)
    rw [flip] at e
    change 0 < w d j
    linarith
  · change w y i = 0 at he
    change w a.val i < 0 at ha
    have e := hh i i.swap (by rw [flip,he,neg_zero]) (by rw [flip]; linarith)
    rw [flip] at e
    change w d i < 0
    linarith
  exact hh i j he ha

#print axioms meet
#print axioms refines
#print axioms central
end Point
end Wall
end ClassicalFPP.SectionSeven.SignedOrder

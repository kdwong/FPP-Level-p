import ClassicalFPP.SectionEightChainPosition

/-! The only obstruction at an isolated integral zero. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionEight
open SectionSix UnitaryBlockDatum
variable {I : Type} [Fintype I] {S : Sites I} {p q : ℕ}
  {B : UnitaryBlockDatum p q} {s : ℝ} {d : ℕ} {t : ℤ}

namespace Rows
variable (R : Rows S B s) (L : Longest S d t) (hd : B.IsValid)

/-- A change in the row $r$ would lower its innermost coordinate
against the zero site. All site coordinates are doubled. -/
def blocked (R : Rows S B s) (d : ℕ) (r : Bool) (k : Fin B.length) : Prop :=
  d = 1 ∧ ∃ x, S.radius x = 4 ∧
    if r then ∃ i, B.topBlock i = k ∧ R.top i = x
         else ∃ j, B.bottomBlock j = k ∧ R.bottom j = x

theorem blocked_site {r k} (h : R.blocked d r k) :
    ∃ i, S.radius i = 4 ∧ S.content i = (B.block k).content - s ∧
      (if r then 0 < S.val i else S.val i < 0) := by
  obtain ⟨_,x,hx,he⟩ := h
  refine ⟨x,hx,?_⟩
  cases r
  · obtain ⟨j,rfl,rfl⟩ := he
    exact ⟨R.bottom_content j,R.minus j⟩
  obtain ⟨i,rfl,rfl⟩ := he
  exact ⟨R.top_content i,R.plus i⟩

include L in
theorem blocked_center {r k} (h : R.blocked d r k) : (B.block k).content = s + 1 := by
  obtain ⟨x,hx,hc,_⟩ := R.blocked_site h
  have := h.1
  subst d
  linarith [L.touching_content hx]

include L hd in
theorem blocked_first {r k} (h : R.blocked d r k) : k.val = 0 := by
  obtain ⟨x,hx,hc,_⟩ := R.blocked_site h
  have := h.1
  subst d
  by_contra hn
  let a : Fin B.length := ⟨0,by omega⟩
  obtain ⟨y,hy,ha⟩ := R.block_mem hd a
  have le : S.radius x ≤ S.radius y := by
    obtain ⟨z,hz⟩ := L.zero_of_one
    rw [hx]
    exact S.zero_separated hz (show z ≠ y from fun h ↦ hy (h ▸ hz))
  have lt : (B.block a).content < (B.block k).content :=
    hd.2.1 (show a < k from Fin.lt_def.mpr (Nat.pos_of_ne_zero hn))
  linarith [S.content_mono le]

include L in
theorem blocked_unique {r k} (h : R.blocked d r k) : ¬ R.blocked d (!r) k := by
  intro h'
  obtain ⟨x,hx,_,h₁⟩ := R.blocked_site h
  obtain ⟨y,hy,_,h₂⟩ := R.blocked_site h'
  have := h.1
  subst d
  rw [L.at_most_one hx hy] at h₁
  cases r
  · exact (show S.val y < 0 from h₁).asymm h₂
  exact (show 0 < S.val y from h₁).asymm h₂

include L hd in
/-- A balanced block touching the isolated zero is a parallelogram.
Its orientation prescribes the direction raising the touching row. -/
theorem blocked_shape {r k} (h : R.blocked d r k)
    (hn : (B.block k).shape ≠ .trapezoid) :
    (B.block k).shape = (if r then .parallelogramMinus else .parallelogramPlus) := by
  have he : (B.block k).topSize = (B.block k).bottomSize := by
    have hv := (hd.1 k).2.1
    cases hh : (B.block k).shape <;> simp [hh] at hv hn <;> exact hv
  obtain ⟨rfl,x,hx,hrow⟩ := h
  obtain ⟨i,j,hij,hm⟩ := R.mate hd k he r x hrow
  have ht := R.distinct i j
  cases r
  · change R.bottom j = x at hij
    subst x
    have hu := L.opposite_free hx (R.plus i).ne' ht
    have hh : (6 : ℝ) ≤ S.radius (R.top i) := by exact_mod_cast hu
    rw [hx] at hm
    cases hg : (B.block k).shape <;>
      simp [hg,UnitaryBlock.orientationOffset] at hm hn ⊢ <;> linarith
  change R.top i = x at hij
  subst x
  have hu := L.opposite_free hx (R.minus j).ne ht.symm
  have hh : (6 : ℝ) ≤ S.radius (R.bottom j) := by exact_mod_cast hu
  rw [hx] at hm
  cases hg : (B.block k).shape <;>
    simp [hg,UnitaryBlock.orientationOffset] at hm hn ⊢ <;> linarith

/-- The boundary conditions of the unitary direction lemma hold for
the folded rows of a quaternionic orthogonal group. -/
def boundary (R : Rows S B s) (L : Longest S d t) (hd : B.IsValid) :
    LowerBoundary B s where
  blocked := R.blocked d
  first _ _ h := R.blocked_first L hd h
  unique _ _ h := R.blocked_unique L h
  small _ _ h := (R.blocked_center L h).le
  rectangle r k h hc := by
    have he := R.blocked_shape L hd h (by simp [hc])
    cases r <;> simp [hc] at he
  inward _ _ h hn := .inr (R.blocked_shape L hd h hn)

end Rows
end ClassicalFPP.SectionEight

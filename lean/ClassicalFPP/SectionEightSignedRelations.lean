import SharedGK.Modules.Basic
import ClassicalFPP.SectionEightSignedOrder
import ClassicalFPP.SectionNineDescents

/-! Reduced products for signed permutations. The last two simple reflections
satisfy a relation of length four. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.Signed
open SectionNine
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {n : ℕ} {X : Type*}
local notation "I" => Fin (n+1)
local notation "E" => Fin n
local notation "l" => Fin.last n

abbrev Falls (w : Signed n) (i : E) := act w label i.castSucc < act w label i.succ
abbrev EndFalls (w : Signed n) := act w label l < 0
abbrev order (w : Signed n) := toLex (act w label)

variable {w : Signed n} {i j : Fin n}

theorem swap_increases (hi : Falls w i) : order w < order (swap w i) := by
  refine ⟨i.castSucc,?_,?_⟩
  · intro k hk
    exact congrArg (act w label)
      (Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans Fin.castSucc_lt_succ).ne).symm
  change act w label i.castSucc < act (swap w i) label i.castSucc
  rw [swap_act,Function.comp_apply,adjacent,Equiv.swap_apply_left]
  exact hi

theorem flip_increases (h : EndFalls w) : order w < order (flip w) := by
  refine ⟨l,?_,?_⟩
  · intro k hk
    change act w label k = act (flip w) label k
    rw [flip_act,lastChange,if_neg hk.ne]
  change act w label l < act (flip w) label l
  rw [flip_act,lastChange,if_pos rfl]
  exact lt_trans h (neg_pos.mpr h)

theorem eq_of_act_label {u v : Signed n} (h : act u label = act v label) : u = v := by
  have hu (k : I) : |act u label k| = label (u.1 k) := by
    unfold act
    split <;> simp [(label_pos (u.1 k)).le]
  have hv (k : I) : |act v label k| = label (v.1 k) := by
    unfold act
    split <;> simp [(label_pos (v.1 k)).le]
  have e (k : I) := label_strict.injective ((hu k).symm.trans (by rw [h,hv]))
  refine Prod.ext (Equiv.ext e) (funext fun k ↦ ?_)
  have hk := congrFun h k
  have hp := label_pos (v.1 k)
  unfold act at hk
  rw [e] at hk
  cases a : u.2 k <;> cases b : v.2 k <;> simp [a,b] at hk ⊢ <;> linarith

theorem separate_end (hi : i.succ ≠ l) : adjacent i l = l :=
  Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne' hi.symm

theorem swap_flip (w : Signed n) (hi : i.succ ≠ l) : flip (swap w i) = swap (flip w) i := by
  apply eq_of_act_label
  funext k
  have hk : adjacent i k = l ↔ k = l := by
    rw [← show adjacent i k = adjacent i l ↔ adjacent i k = l by rw [separate_end hi]]
    exact (adjacent i).injective.eq_iff
  simp only [flip_act,swap_act,Function.comp_apply,lastChange,hk]

theorem end_braid (w : Signed n) (hi : i.succ = l) :
    flip (swap (flip (swap w i)) i) = swap (flip (swap (flip w) i)) i := by
  apply eq_of_act_label
  funext k
  have hn := (Fin.castSucc_lt_last i).ne
  rcases eq_or_ne k i.castSucc with rfl|hk
  · simp [swap_act,flip_act,lastChange,adjacent,← hi,Fin.castSucc_lt_succ.ne]
  rcases eq_or_ne k l with rfl|hl
  · simp [swap_act,flip_act,lastChange,adjacent,← hi,Fin.castSucc_lt_succ.ne]
  have h := Equiv.swap_apply_of_ne_of_ne hk (show k ≠ i.succ from fun h ↦ hl (h.trans hi))
  simp only [swap_act,flip_act,lastChange,Function.comp_apply,adjacent,h]

theorem end_descents (he : i.succ = l) (hi : Falls w i) (hl : EndFalls w) :
    EndFalls (swap w i) ∧ Falls (flip (swap w i)) i ∧ EndFalls (swap (flip (swap w i)) i) ∧
    Falls (flip w) i ∧ EndFalls (swap (flip w) i) ∧ Falls (flip (swap (flip w) i)) i := by
  have hn := (Fin.castSucc_lt_last i).ne
  have h₁ : adjacent i l = i.castSucc := by rw [← he]; exact Equiv.swap_apply_right _ _
  have h₂ : adjacent i i.castSucc = l := (Equiv.swap_apply_left _ _).trans he
  simp only [EndFalls,Falls,he,flip_act,swap_act,Function.comp_apply,lastChange,
    if_neg hn,if_true,h₁,h₂] at hi hl ⊢
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- The four relations between distinct simple reflections at a common descent. -/
structure Relations (n : ℕ) (X : Type*) where
  first : X
  pair : Signed n → Fin n → X → X
  last : Signed n → X → X
  commute (w : Signed n) (i j : Fin n) (h : i.succ < j.castSucc)
      (hi : Falls w i) (hj : Falls w j) (z : X) :
    pair w i (pair (swap w i) j z) = pair w j (pair (swap w j) i z)
  braid (w : Signed n) (i j : Fin n) (h : i.succ = j.castSucc)
      (hi : Falls w i) (hj : Falls w j) (z : X) :
    pair w i (pair (swap w i) j (pair (swap (swap w i) j) i z)) =
    pair w j (pair (swap w j) i (pair (swap (swap w j) i) j z))
  end_commute (w : Signed n) (i : Fin n) (h : i.succ ≠ Fin.last n)
      (hi : Falls w i) (hl : EndFalls w) (z : X) :
    pair w i (last (swap w i) z) = last w (pair (flip w) i z)
  end_braid (w : Signed n) (i : Fin n) (h : i.succ = Fin.last n)
      (hi : Falls w i) (hl : EndFalls w) (z : X) :
    pair w i (last (swap w i) (pair (flip (swap w i)) i (last (swap (flip (swap w i)) i) z))) =
    last w (pair (flip w) i (last (swap (flip w) i) (pair (flip (swap (flip w) i)) i z)))

namespace Relations
variable (R : Relations n X)

inductive Value : Signed n → X → Prop where
  | first : Value (neutral n) R.first
  | pair {w : Signed n} (i : E) (hi : Falls w i) {v : X} (hv : Value (swap w i) v) :
      Value w (R.pair w i v)
  | last {w : Signed n} (hl : EndFalls w) {v : X} (hv : Value (flip w) v) :
      Value w (R.last w v)

theorem exists_value : ∀ w, ∃ z, R.Value w z := by
  apply Signed.induction label label_strict.antitone (fun k ↦ (label_pos k).le)
  · intro w hw
    rw [label_faithful w hw]
    exact ⟨_,.first⟩
  · rintro w i hi ⟨z,hz⟩
    exact ⟨_,.pair i hi hz⟩
  rintro w hl ⟨z,hz⟩
  exact ⟨_,.last hl hz⟩


private def UniqueAt (w : Signed n) := ∀ x y, R.Value w x → R.Value w y → x = y

private theorem ordered (hu : ∀ u, order w < order u → R.UniqueAt u)
    (hi : Falls w i) (hj : Falls w j) (h : i < j)
    {x y : X} (hx : R.Value (swap w i) x) (hy : R.Value (swap w j) y) :
    R.pair w i x = R.pair w j y := by
  have ui := hu _ (swap_increases hi)
  have uj := hu _ (swap_increases hj)
  by_cases he : i.succ = j.castSucc
  · have h₀ : act w label i.castSucc < act w label j.succ := hi.trans (by rw [he]; exact hj)
    obtain ⟨hr,hl,ha,hb⟩ := Descent.overlap he
    have hd : Falls (swap w i) j ∧ Falls (swap (swap w i) j) i ∧
        Falls (swap w j) i ∧ Falls (swap (swap w j) i) j := by
      simp only [Falls,swap_act,Function.comp_apply,hr,hl,ha,hb]
      simp only [adjacent,Equiv.swap_apply_left,Equiv.swap_apply_right]
      exact ⟨h₀,by rw [he]; exact hj,h₀,by rw [← he]; exact hi⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hd
    have e : swap (swap (swap w i) j) i = swap (swap (swap w j) i) j :=
      eq_of_act_label (funext fun k ↦ congrArg (act w label) (Descent.overlapping_braid he k))
    obtain ⟨z,hz⟩ := R.exists_value (swap (swap (swap w i) j) i)
    have ex := ui x _ hx (.pair j h₁ (.pair i h₂ hz))
    rw [e] at hz
    have ey := uj y _ hy (.pair i h₃ (.pair j h₄ hz))
    rw [ex,ey]
    exact R.braid w i j he hi hj z
  have hf : i.succ < j.castSucc := lt_of_le_of_ne (show i.val + 1 ≤ j.val from h) he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Descent.disjoint hf
  have ha : Falls (swap w i) j := by
    simpa only [Falls,swap_act,Function.comp_apply,h₁,h₂] using hj
  have hb : Falls (swap w j) i := by
    simpa only [Falls,swap_act,Function.comp_apply,h₃,h₄] using hi
  have e : swap (swap w i) j = swap (swap w j) i :=
    eq_of_act_label (funext fun k ↦ congrArg (act w label) (Descent.disjoint_commute hf k))
  obtain ⟨z,hz⟩ := R.exists_value (swap (swap w i) j)
  have ex := ui x _ hx (.pair j ha hz)
  rw [e] at hz
  have ey := uj y _ hy (.pair i hb hz)
  rw [ex,ey]
  exact R.commute w i j hf hi hj z

private theorem mixed (hu : ∀ u, order w < order u → R.UniqueAt u)
    (hi : Falls w i) (hl : EndFalls w)
    {x y : X} (hx : R.Value (swap w i) x) (hy : R.Value (flip w) y) :
    R.pair w i x = R.last w y := by
  have ui := hu _ (swap_increases hi)
  have ul := hu _ (flip_increases hl)
  by_cases he : i.succ = l
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := end_descents he hi hl
    obtain ⟨z,hz⟩ := R.exists_value (flip (swap (flip (swap w i)) i))
    have ex := ui x _ hx (.last h₁ (.pair i h₂ (.last h₃ hz)))
    rw [Signed.end_braid w he] at hz
    have ey := ul y _ hy (.pair i h₄ (.last h₅ (.pair i h₆ hz)))
    rw [ex,ey]
    exact R.end_braid w i he hi hl z
  have ha : EndFalls (swap w i) := by
    simpa only [EndFalls,swap_act,Function.comp_apply,separate_end he] using hl
  have hb : Falls (flip w) i := by
    simpa only [Falls,flip_act,lastChange,if_neg he,if_neg (Fin.castSucc_lt_last i).ne] using hi
  obtain ⟨z,hz⟩ := R.exists_value (flip (swap w i))
  have ex := ui x _ hx (.last ha hz)
  rw [swap_flip w he] at hz
  have ey := ul y _ hy (.pair i hb hz)
  rw [ex,ey]
  exact R.end_commute w i he hi hl z

private theorem unique_of_larger (w : Signed n)
    (h : ∀ u, order w < order u → R.UniqueAt u) : R.UniqueAt w := by
  intro x y hx hy
  cases hx with
  | first =>
    cases hy with
    | first => rfl
    | pair j hj => exact False.elim ((label_strict (show j.castSucc < j.succ from Fin.castSucc_lt_succ)).asymm hj)
    | last hl => exact False.elim ((label_pos l).asymm hl)
  | pair i hi hx =>
    cases hy with
    | first => exact False.elim ((label_strict (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).asymm hi)
    | pair j hj hy =>
      rcases lt_trichotomy i j with hij|rfl|hij
      · exact R.ordered h hi hj hij hx hy
      · exact congrArg _ (h _ (swap_increases hi) _ _ hx hy)
      · exact (R.ordered h hj hi hij hy hx).symm
    | last hl hy => exact R.mixed h hi hl hx hy
  | last hl hx =>
    cases hy with
    | first => exact False.elim ((label_pos l).asymm hl)
    | pair i hi hy => exact (R.mixed h hi hl hy hx).symm
    | last _ hy => exact congrArg _ (h _ (flip_increases hl) _ _ hx hy)

/-- Every reduced expression for the same signed permutation has the same value. -/
theorem unique {x y : X} (hx : R.Value w x) (hy : R.Value w y) : x = y := by
  by_contra h
  let bad := Finset.univ.filter fun u ↦ ¬ R.UniqueAt u
  have hn : bad.Nonempty :=
    ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hu ↦ h (hu x y hx hy)⟩⟩
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image bad order hn
  apply (Finset.mem_filter.mp hu).2
  apply R.unique_of_larger
  intro v hv
  by_contra h'
  exact (hm v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)).not_gt hv

def product (w : Signed n) := Classical.choose (R.exists_value w)

theorem value (w : Signed n) : R.Value w (R.product w) := Classical.choose_spec (R.exists_value w)

theorem product_one : R.product (neutral n) = R.first := R.unique (R.value _) .first

theorem product_pair (hi : Falls w i) :
    R.product w = R.pair w i (R.product (swap w i)) :=
  R.unique (R.value w) (.pair i hi (R.value _))

theorem product_last (hl : EndFalls w) :
    R.product w = R.last w (R.product (flip w)) :=
  R.unique (R.value w) (.last hl (R.value _))

end Relations
end ClassicalFPP.SectionEight.Signed

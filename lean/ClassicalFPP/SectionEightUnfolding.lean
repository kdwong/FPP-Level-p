import ClassicalFPP.SectionEightFolding

/-! Unfolding a unitary direction to a sum of two distinct basis vectors. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionFour
variable {p q : ℕ} (m : Fin (p+q) → ℤ) (δ : ℤ)

def delta (ε : UnitaryDirection) : ℤ := if ε = .plus then 2 else -2

def change (ε : UnitaryDirection) (i : Fin p) (j : Fin q) (k : Fin (p+q)) : ℤ :=
  m k + if k = foldedTopIndex q i ∨ k = foldedBottomIndex p j then delta ε else 0

theorem fold_change (ε : UnitaryDirection) (i : Fin p) (j : Fin q) :
    folded (change m ε i j) δ = (folded m δ).shift ε i j := by
  unfold folded UnitaryWeight.shift
  dsimp only
  congr 1
  · funext a
    by_cases ha : a = i <;> cases ε <;>
      simp [change,delta,ha] <;> ring
  funext b
  by_cases hb : b = j <;> cases ε <;>
    simp [change,delta,hb] <;> ring

theorem upper_dominant (h : (folded m δ).IsDominantIntegral)
    {a b : Fin (p+q)} (hab : a ≤ b) (hb : b.val < p) :
    m b ≤ m a := by
  have ha : a.val < p := lt_of_le_of_lt hab hb
  have h₀ := h.1 (show (⟨a.val,ha⟩ : Fin p) ≤ ⟨b.val,hb⟩ from hab)
  change ((m b : ℝ) - δ)/2 + q ≤ ((m a : ℝ) - δ)/2 + q at h₀
  exact_mod_cast (by linarith : (m b : ℝ) ≤ m a)

theorem lower_dominant (h : (folded m δ).IsDominantIntegral)
    {a b : Fin (p+q)} (hab : a ≤ b) (ha : p ≤ a.val) :
    m b ≤ m a := by
  have hb : p ≤ b.val := ha.trans hab
  let i : Fin q := ⟨a.val-p,by have := a.isLt; omega⟩
  let j : Fin q := ⟨b.val-p,by have := b.isLt; omega⟩
  have hi : foldedBottomIndex p i.rev = a := by
    rw [foldedBottomIndex,Fin.rev_rev]
    exact Fin.ext (Nat.add_sub_of_le ha)
  have hj : foldedBottomIndex p j.rev = b := by
    rw [foldedBottomIndex,Fin.rev_rev]
    exact Fin.ext (Nat.add_sub_of_le hb)
  have h₀ := h.2.1 (show j.rev ≤ i.rev from Fin.rev_le_rev.mpr (Nat.sub_le_sub_right hab p))
  simp only [folded,hi,hj] at h₀
  exact_mod_cast (by linarith : (m b : ℝ) ≤ m a)

/-- Once the compact junction is strict, either unitary direction unfolds
to a dominant exterior-square weight whenever it is dominant in the two rows. -/
theorem unfold_dominant (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (h : ((folded m δ).shift ε i j).IsDominantIntegral)
    (hp : ∀ a b, m a % 2 = m b % 2)
    (hb : ∀ a b, a.val < p → p ≤ b.val → m b < m a) :
    Antitone (change m ε i j) := by
  rw [← fold_change] at h
  intro a b hab
  by_cases ha : p ≤ a.val
  · exact lower_dominant _ _ h hab ha
  by_cases he : b.val < p
  · exact upper_dominant _ _ h hab he
  have := hp a b
  have := hb a b (by omega) (by omega)
  unfold change delta
  split_ifs <;> omega

variable {m}

theorem Longest.unfold_empty {hm : Antitone m} {hp : ∀ a b, m a % 2 = m b % 2}
    {t : ℤ} (L : Longest (Sites.ofWeight m hm hp) 0 t)
    (hc : ∀ i, 0 < (Sites.ofWeight m hm hp).val i ↔ i.val < p)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (h : ((folded m δ).shift ε i j).IsDominantIntegral) :
    Antitone (change m ε i j) := by
  refine unfold_dominant m δ ε i j h hp ?_
  intro a b ha hb
  let c : Fin (p+q) := ⟨p-1,by omega⟩
  let d : Fin (p+q) := ⟨p,by have := b.isLt; omega⟩
  have hc₀ := (hc c).mpr (by dsimp [c]; omega)
  have hd : (Sites.ofWeight m hm hp).val d < 0 := by
    have := L.nonzero d
    have := (hc d).not.mpr (by dsimp [d]; omega)
    omega
  have hs := L.strict_junction hc₀ hd
  have hca := hm (show a ≤ c by change a.val ≤ p-1; omega)
  have hbd := hm (show d ≤ b from hb)
  simp only [Sites.ofWeight] at hs
  have : c.val = p-1 := rfl
  have : d.val = p := rfl
  omega

end ClassicalFPP.SectionEight

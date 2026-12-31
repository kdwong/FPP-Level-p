import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneGradingBlocks
import AlgebraicFPP.PlaneDeformation

/-! Removing the distinction between the zero exponents in a regular flag. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSeven.SignedOrder
variable {r m : ℕ} {l : Fin r → ℕ} {x y : Fin r → ℝ} {h : ℝ} {a b d : Grade r}
local notation "I₀" => moving l x h
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "par" => SignedOrder.line x (I₀)

def Supports (x : Fin r → ℝ) (a : Grade r) : Prop :=
  ∀ i, x i ≠ 0 → 0 < a.val i

def face (x : Fin r → ℝ) (a : Grade r) (i : Fin r) : ℝ :=
  if x i = 0 then 0 else a.val i

theorem height_ne (a : Grade r) (i : Fin r) : a.val i ≠ 0 := by
  intro e
  exact Sum.inl_ne_inr (a.property (show w a.val (.inl i) = w a.val (.inr i)
    by rw [weight_pos,weight_neg,e,neg_zero]))

theorem Dominant.supports (hd : Dominant x d) (hn : ∀ i, 0 ≤ x i) :
    Supports x d := by
  intro i hi
  have hp := (hn i).lt_of_ne (Ne.symm hi)
  by_contra! h₀
  have ht := h₀.lt_of_ne (height_ne d i)
  have e := hd (.inl i) (.inr i) (by rw [weight_pos,weight_neg]; linarith)
  rw [weight_pos,weight_neg] at e
  linarith

theorem BlockOrders.supports {I : Finset (Fin r)} (H : BlockOrders x I a b)
    (hn : ∀ i, 0 ≤ x i) : Supports x a := by
  intro i hi
  have hp := (hn i).lt_of_ne (Ne.symm hi)
  by_contra! h₀
  have ht := h₀.lt_of_ne (height_ne a i)
  have he : w a.val (.inl i) < w a.val (.inr i) := by rw [weight_pos,weight_neg]; linarith
  have h₁ := H.primary _ _ he
  rw [weight_pos,weight_neg] at h₁
  have hn₀ : 0 ≤ slope I i := by unfold slope; split <;> norm_num
  have e := H.secondary _ _ he (by rw [weight_pos,weight_neg]; linarith)
  rw [weight_pos,weight_neg] at e
  linarith

theorem face_value (x : Fin r → ℝ) (a : Grade r) (p : Spaces r) :
    eigenvalue (face x a) p = if eigenvalue x p = 0 then 0 else eigenvalue a.val p := by
  rcases p with _|(i|i) <;> simp [face,eigenvalue]
  split <;> simp

theorem Supports.sign (H : Supports x a) (hn : ∀ i, 0 ≤ x i)
    (p : Spaces r) (hp : eigenvalue x p ≠ 0) :
    (0 < eigenvalue x p ↔ 0 < eigenvalue a.val p) ∧
    (eigenvalue x p < 0 ↔ eigenvalue a.val p < 0) := by
  rcases p with _|(i|i)
  · exact (hp rfl).elim
  · simp only [eigenvalue,weight_pos] at *
    have e := H i hp
    exact ⟨iff_of_true ((hn i).lt_of_ne (Ne.symm hp)) e, iff_of_false (hn i).not_gt e.not_gt⟩
  · simp only [ne_eq,eigenvalue,weight_neg,neg_eq_zero,neg_lt_zero,neg_pos] at *
    have e := H i hp
    exact ⟨iff_of_false (hn i).not_gt e.not_gt,iff_of_true ((hn i).lt_of_ne (Ne.symm hp)) e⟩

theorem Supports.dominant (H : Supports x a) (hn : ∀ i, 0 ≤ x i)
    (H₀ : ∀ i, x i = 0 → i ∉ I₀)
    (B : BlockOrders x (I₀) a b) : Dominant (face x a) a := by
  intro p q hlt
  have h' : w (slope (I₀)) p ≤ w (slope (I₀)) q := B.primary p q hlt
  have hzero (u : Fin r ⊕ Fin r) (he : w x u = 0) : w (slope (I₀)) u = 0 := by
    rcases u with i|i <;> simp only [weight_pos,weight_neg,neg_eq_zero] at he ⊢ <;>
      simp [slope,H₀ i he]
  have same (u : Fin r ⊕ Fin r) (hu : w x u ≠ 0) :=
    H.sign hn (some u) hu
  change eigenvalue (face x a) (some p) ≤ eigenvalue (face x a) (some q)
  rw [face_value,face_value]
  change (if w x p = 0 then 0 else w a.val p) ≤ (if w x q = 0 then 0 else w a.val q)
  by_cases hp : w x p = 0
  · rw [if_pos hp]
    split
    · exact le_rfl
    rename_i hq
    apply le_of_lt
    apply (same q hq).1.mp
    rcases lt_or_eq_of_le h' with e|e
    · rw [hzero p hp] at e
      rcases q with i|i
      · change 0 < x i
        rw [weight_pos] at hq
        exact (hn i).lt_of_ne (Ne.symm hq)
      rw [weight_neg] at e
      unfold slope at e
      split at e <;> linarith
    have h₁ := B.secondary _ _ hlt e
    rw [hp] at h₁
    exact h₁.lt_of_ne (Ne.symm hq)
  rw [if_neg hp]
  split
  · rename_i hq
    apply le_of_lt
    apply (same p hp).2.mp
    rcases lt_or_eq_of_le h' with e|e
    · rw [hzero q hq] at e
      rcases p with i|i
      · rw [weight_pos] at e
        unfold slope at e
        split at e <;> linarith
      simp only [weight_neg,neg_eq_zero] at hp
      change -x i < 0
      rw [neg_lt_zero]
      exact (hn i).lt_of_ne (Ne.symm hp)
    have h₁ := B.secondary _ _ hlt e
    rw [hq] at h₁
    exact h₁.lt_of_ne hp
  exact hlt.le

#print axioms Supports.dominant
end ClassicalFPP.SectionSeven.SignedOrder

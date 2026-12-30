import AlgebraicFPP.SpinSignedOrder
import ClassicalFPP.SectionSevenMinimal

/-! The fixed Levi roots and the complementary roots of the spin line. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2300

namespace ClassicalFPP.SectionSeven.SignedOrder
open ClassicalFPP.SectionFour

variable {c : ℕ}
local notation "Idx" => Fin c ⊕ Fin c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable {d : ℕ} {x y : Fin c → ℝ} {I : Finset (Fin c)}

def slope (I : Finset (Fin c)) (i : Fin c) : ℝ := if i ∈ I then 1 else 0

@[simp] theorem weight_pos (u : Fin c → ℝ) (i : Fin c) : w u (.inl i) = u i := by
  simp [OrdinaryInduction.splitDiagonalWeights]

@[simp] theorem weight_neg (u : Fin c → ℝ) (i : Fin c) : w u (.inr i) = -u i := by
  simp [OrdinaryInduction.splitDiagonalWeights]

theorem weight_move (I : Finset (Fin c)) (x : Fin c → ℝ) (v : ℝ) (p : Idx) :
    w (move I x v) p = w x p + v * w (slope I) p := by
  cases p with
  | inl i => by_cases hi : i ∈ I <;> simp [move,slope,hi]
  | inr i => by_cases hi : i ∈ I <;> simp [move,slope,hi,add_comm]

def opposite (a : Grade c) : Grade c := by
  have h (p : Idx) : w (-a.val) p = -w a.val p := by cases p <;> simp
  refine ⟨-a.val,fun i j e ↦ a.property ?_⟩
  rwa [h,h,neg_inj] at e

theorem opposite_lt (a : Grade c) (p q : Idx) :
    w (opposite a).val p < w (opposite a).val q ↔ w a.val q < w a.val p := by
  have h (u : Idx) : w (opposite a).val u = -w a.val u := by
    change w (-a.val) u = _
    cases u <;> simp
  rw [h,h,neg_lt_neg_iff]

def initial (hy : ∀ i, 0 < y i) (hi : Function.Injective y) : Grade c := by
  refine ⟨y,?_⟩
  rintro (i|i) (j|j) e <;> simp only [weight_pos,weight_neg,neg_inj] at e
  · exact congrArg Sum.inl (hi e)
  · linarith [hy i,hy j]
  · linarith [hy i,hy j]
  · exact congrArg Sum.inr (hi e)

structure Refines (a : Grade c) (x : Fin c → ℝ) (I : Finset (Fin c)) : Prop where
  parameter : ∀ p q, w a.val p < w a.val q → w x p ≤ w x q
  direction : ∀ p q, w a.val p < w a.val q → w (slope I) p ≤ w (slope I) q

theorem initial_refines (M : LineMotion d x I) (hy : ∀ i, 0 < y i)
    (hi : Function.Injective y) (ho : ∀ i j, x i < x j → y i < y j) :
    Refines (initial hy hi) x I := by
  have par (i j) (h : y i < y j) : x i ≤ x j :=
    le_of_not_gt (fun e ↦ h.asymm (ho j i e))
  have dir (i j) (h : y i < y j) : slope I i ≤ slope I j := by
    by_cases hu : i ∈ I <;> by_cases hv : j ∈ I <;> norm_num [slope,hu,hv]
    linarith [M.mixed i hu j hv,par i j h]
  have hn (i) : 0 ≤ slope I i := by unfold slope; split <;> norm_num
  constructor
  · rintro (i|i) (j|j) h <;> change w y _ < w y _ at h <;>
      simp only [weight_pos,weight_neg,neg_lt_neg_iff,neg_le_neg_iff] at h ⊢
    · exact par i j h
    · linarith [hy i,hy j]
    · linarith [M.nonneg i,M.nonneg j]
    · exact par j i h
  · rintro (i|i) (j|j) h <;> change w y _ < w y _ at h <;>
      simp only [weight_pos,weight_neg,neg_lt_neg_iff,neg_le_neg_iff] at h ⊢
    · exact dir i j h
    · linarith [hy i,hy j]
    · linarith [hn i,hn j]
    · exact dir j i h

def Forward (u : Fin c → ℝ) (a b : Grade c) : Prop :=
  Respects (fun p q ↦ w u p ≤ w u q) a b

def Active (I : Finset (Fin c)) (a b : Grade c) : Prop :=
  Respects (fun p q ↦ w (slope I) p < w (slope I) q) a b

theorem Refines.forward {a : Grade c} (h : Refines a x I)
    (v : ℝ) (hv : 0 ≤ v) (b : Grade c) : Forward (move I x v) a b := by
  intro p q hc
  rw [weight_move,weight_move]
  exact add_le_add (h.parameter _ _ hc.1) (mul_le_mul_of_nonneg_left
    (h.direction _ _ hc.1) hv)

/-- Reverse the order within each common slope before crossing
the complementary roots. -/
theorem Refines.cut {a : Grade c} (h : Refines a x I) :
    ∃ b : Grade c,
      Respects (fun p q ↦ w (slope I) p = w (slope I) q) a b ∧
        Active I b (opposite a) := by
  obtain ⟨z,hz,hs⟩ := exists_signedFlag_opposite_refinement a.val (slope I) a.property
  refine ⟨⟨z,hz⟩,?_,?_⟩
  · intro p q hc
    rcases (hs q p).mp hc.2 with e | e
    · exact False.elim (e.not_ge (h.direction _ _ hc.1))
    · exact e.1.symm
  · intro p q hc
    rcases (hs p q).mp hc.1 with e | e
    · exact e
    · exact False.elim (e.2.asymm ((opposite_lt a q p).mp hc.2))

theorem fixed_crossed_parameters {a b : Grade c}
    (h : Respects (fun p q ↦ w (slope I) p = w (slope I) q) a b)
    (x : Fin c → ℝ) (v v' : ℝ) (p q : Idx) (hc : Crosses a b p q) :
    w (move I x v) q - w (move I x v) p =
      w (move I x v') q - w (move I x v') p := by
  simp only [weight_move,h p q hc,add_sub_add_right_eq_sub]

end ClassicalFPP.SectionSeven.SignedOrder

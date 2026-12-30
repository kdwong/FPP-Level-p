import ClassicalFPP.SectionEightFork

/-! Even sign changes and the signed compact parameter in type D. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.Sites
variable {ι : Type*} {n : ℕ} (S : Sites ι)

def orientation (i : ι) : ℝ := if 0 ≤ S.val i then 1 else -1

theorem orientation_mul (i : ι) :
    S.orientation i * (S.val i : ℝ) = (S.radius i : ℝ) := by
  unfold orientation radius
  split
  · rename_i h
    rw [abs_of_nonneg h,one_mul]
  · rename_i h
    rw [abs_of_nonpos (le_of_not_ge h),neg_one_mul,Int.cast_neg]

theorem orientation_sign (i : ι) : S.orientation i = 1 ∨ S.orientation i = -1 := by
  unfold orientation
  split <;> simp

variable [Fintype ι]

def paritySign : ℝ := ∏ i, S.orientation i

theorem parity_sq : S.paritySign * S.paritySign = 1 := by
  rw [paritySign,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rcases S.orientation_sign i with h|h <;> simp [h]

theorem parity_sign : S.paritySign = 1 ∨ S.paritySign = -1 := by
  have he : (S.paritySign-1) * (S.paritySign+1) = 0 := by linarith [S.parity_sq]
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  exact Or.inr (eq_neg_of_add_eq_zero_left h)

variable (e : ι ≃ Fin n)

/-- The sign changes in the Weyl element sending the doubled sites to
increasing absolute values with a possibly negative first coordinate. -/
def signs (i : ι) : ℝ :=
  (if (e i).val = 0 then S.paritySign else 1) * S.orientation i

theorem signs_even : (∏ i, S.signs e i) = 1 := by
  cases n with
  | zero =>
    let _ : IsEmpty ι := ⟨fun i ↦ Fin.elim0 (e i)⟩
    simp
  | succ k =>
    unfold signs
    rw [Finset.prod_mul_distrib]
    have he : (∏ i, if (e i).val = 0 then S.paritySign else 1) = S.paritySign := by
      rw [Finset.prod_eq_single (e.symm 0)]
      · simp
      · intro i _ hi
        exact if_neg (fun h ↦ hi (e.eq_symm_apply.mpr (Fin.ext h)))
      · simp
    rw [he]
    exact S.parity_sq

theorem signs_unit (i : ι) : S.signs e i = 1 ∨ S.signs e i = -1 := by
  unfold signs
  split
  · rcases S.parity_sign with h|h <;> rcases S.orientation_sign i with a|a <;> simp [h,a]
  simpa only [one_mul] using S.orientation_sign i

theorem signs_apply (i : ι) :
    S.signs e i * ((S.val i : ℝ)/2) = fork e S.paritySign (fun j ↦ (S.radius j : ℝ)/2) i := by
  unfold signs fork
  rw [mul_assoc, ← mul_div_assoc, S.orientation_mul]
  split <;> simp

/-- Unfolding the projected weight to the original signed positions. -/
def signedContent (i : ι) : ℝ := S.orientation i * S.content i

theorem signed_eq (i : ι) : S.signedContent i = ((S.val i).sign : ℝ) * S.content i := by
  unfold signedContent orientation
  rcases lt_trichotomy (S.val i) 0 with h|h|h
  · rw [if_neg (not_le.mpr h), Int.sign_eq_neg_one_of_neg h]
    simp
  · simp [(S.content_zero_iff i).mpr h]
  rw [if_pos h.le,Int.sign_eq_one_of_pos h]
  simp

variable {S e}

/-- The signed coordinates of $\lambda_a$ are independent of the ordering
of equal radii. The Weyl element has an even number of sign changes. -/
theorem Ordered.signed_projection (h : S.Ordered e) (p : ι → ℝ)
    (hp : Projects e (fun i ↦ S.signs e i * ((S.val i : ℝ) / 2) - (e i).val) p) :
    (∏ i, S.signs e i) = 1 ∧ ∀ i, S.signs e i * p i = S.signedContent i := by
  refine ⟨S.signs_even e,?_⟩
  simp only [signs_apply] at hp
  rw [(h.fork_projects S.parity_sign p).mp hp]
  intro i
  unfold signs fork signedContent
  split
  · rcases S.parity_sign with he|he <;> rw [he] <;> ring
  ring

end ClassicalFPP.SectionEight.Sites

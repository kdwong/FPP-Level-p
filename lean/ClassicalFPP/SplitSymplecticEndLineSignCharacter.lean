import ClassicalFPP.SplitSymplecticEndLineParameterCharacter

/-!
# The sign factor of the real symplectic line character

The nonzero real scalar on the distinguished isotropic line determines a
sign character. Together with its logarithmic absolute value, it gives
the line factor `sgn^m |·|^x` of the paper's inducing datum.
-/

noncomputable section
open Matrix ClassicalFPP.NormalizedParabolic

namespace ClassicalFPP.SplitSymplecticEnd

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (n : ℕ) (i : Fin n)
local notation "P" => realLineParabolic n i

/-- The sign of the real scalar on the distinguished isotropic line. -/
def realLineSignCharacter : P →* ℂˣ :=
  ((Units.map Complex.ofRealHom).comp (realLineCharacter n i)) *
    realLineParameterCharacter n i (-1)

theorem realLineSignCharacter_apply (g : P) :
    (realLineSignCharacter n i g : ℂ) =
      (SignType.sign (realLineScalar n i g) : ℂ) := by
  let a := realLineScalar n i g
  have ha : a ≠ 0 := realLineScalar_ne_zero n i g
  have habs : |a| > 0 := abs_pos.mpr ha
  change (a : ℂ) * Complex.exp (-1 * (Real.log a : ℂ)) =
    (SignType.sign a : ℂ)
  rw [neg_one_mul, Complex.exp_neg, ← Complex.ofReal_exp,
    ← Real.log_abs a, Real.exp_log habs]
  rw [← Complex.ofReal_inv]
  have hs : a / |a| = (SignType.sign a : ℝ) := by
    apply (div_eq_iff (ne_of_gt habs)).2
    simpa [mul_comm] using (sign_mul_abs a).symm
  have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hs
  cases hsign : SignType.sign a <;> simpa [div_eq_mul_inv, hsign] using hc

/-- The parity factor in the symplectic end inducing datum. -/
def realLineParityCharacter (m : ℕ) : P →* ℂˣ :=
  realLineSignCharacter n i ^ m

theorem realLineParityCharacter_apply (m : ℕ) (g : P) :
    (realLineParityCharacter n i m g : ℂ) =
      (SignType.sign (realLineScalar n i g) : ℂ) ^ m := by
  change (realLineSignCharacter n i g : ℂ) ^ m = _
  rw [realLineSignCharacter_apply]

/-- The unnormalized line factor `sgn^m |·|^x`. -/
def realLineSignedParameterCharacter (m : ℕ) (x : ℂ) : P →* ℂˣ :=
  realLineParityCharacter n i m * realLineParameterCharacter n i x

theorem realLineSignedParameterCharacter_apply (m : ℕ) (x : ℂ) (g : P) :
    (realLineSignedParameterCharacter n i m x g : ℂ) =
      (SignType.sign (realLineScalar n i g) : ℂ) ^ m *
        Complex.exp (x * (Real.log (realLineScalar n i g) : ℂ)) := by
  rw [realLineSignedParameterCharacter, MonoidHom.mul_apply, Units.val_mul,
    realLineParityCharacter_apply, realLineParameterCharacter_apply]
  rfl

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "r" => Fintype.card (Unit ⊕ J)
local notation "i₀" => ((Fintype.equivFin (Unit ⊕ J)) (Sum.inl ()))

theorem realLineParityCharacter_compact_apply (m : ℕ)
    (c : endCompactIntersectionProduct J) :
    (realLineParityCharacter r i₀ m (compactParabolicInclusion c) : ℂ) =
      (c.1.val : ℂ) ^ m := by
  rw [realLineParityCharacter_apply, lineScalar_on_compact]
  have hs : c.1.val * c.1.val = (1 : ℝ) := by
    simpa using c.1.property.1
  have hc : c.1.val = 1 ∨ c.1.val = -1 :=
    mul_self_eq_one_iff.mp hs
  rcases hc with h | h <;> simp [h]

theorem realLineSignedParameterCharacter_compact_apply (m : ℕ) (x : ℂ)
    (c : endCompactIntersectionProduct J) :
    (realLineSignedParameterCharacter r i₀ m x (compactParabolicInclusion c) : ℂ) =
      (c.1.val : ℂ) ^ m := by
  rw [realLineSignedParameterCharacter, MonoidHom.mul_apply, Units.val_mul,
    realLineParityCharacter_compact_apply]
  have hc := congrArg (fun f : endCompactIntersectionProduct J →* ℂˣ ↦ f c)
    (realLineParameterCharacter_compact (J := J) x)
  simp only [MonoidHom.comp_apply, MonoidHom.one_apply] at hc
  simp [hc]

end ClassicalFPP.SplitSymplecticEnd

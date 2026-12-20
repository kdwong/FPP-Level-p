import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactAdmissibility

/-! Rotation covariance of the two-string plane Lie action. -/

noncomputable section

open Matrix Representation
open scoped Matrix TensorProduct Matrix.Norms.Operator Manifold ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour.RealPlane

/-- The defining circle character on the positive complex weight line. -/
def circlePositiveScalar (t : ℝ) : ℂ :=
  (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)

/-- The defining circle character on the negative complex weight line. -/
def circleNegativeScalar (t : ℝ) : ℂ :=
  (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)

private theorem circlePositiveScalar_mul_negative (t : ℝ) :
    circlePositiveScalar t * circleNegativeScalar t = 1 := by
  have h : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  dsimp [circlePositiveScalar, circleNegativeScalar]
  calc
    _ = (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 := by
      ring_nf
      simp [Complex.I_sq]
    _ = 1 := h

private theorem circlePositiveScalar_shift (t : ℝ) (a : ℕ) :
    circlePositiveScalar t ^ (a + 2) =
      circlePositiveScalar t ^ 2 * circlePositiveScalar t ^ a := by
  rw [pow_add]
  ring

private theorem circleNegativeScalar_down_shift (t : ℝ) (a : ℕ) :
    circleNegativeScalar t ^ a =
      circlePositiveScalar t ^ 2 * circleNegativeScalar t ^ (a + 2) := by
  have h2 : circlePositiveScalar t ^ 2 * circleNegativeScalar t ^ 2 = 1 := by
    rw [← mul_pow, circlePositiveScalar_mul_negative, one_pow]
  rw [pow_add]
  calc
    circleNegativeScalar t ^ a = 1 * circleNegativeScalar t ^ a := by ring
    _ = (circlePositiveScalar t ^ 2 * circleNegativeScalar t ^ 2) *
          circleNegativeScalar t ^ a := by rw [h2]
    _ = circlePositiveScalar t ^ 2 *
          (circleNegativeScalar t ^ a * circleNegativeScalar t ^ 2) := by ring

private theorem circleNegativeScalar_shift (t : ℝ) (a : ℕ) :
    circleNegativeScalar t ^ (a + 2) =
      circleNegativeScalar t ^ 2 * circleNegativeScalar t ^ a := by
  rw [pow_add]
  ring

private theorem circlePositiveScalar_down_shift (t : ℝ) (a : ℕ) :
    circlePositiveScalar t ^ a =
      circleNegativeScalar t ^ 2 * circlePositiveScalar t ^ (a + 2) := by
  have h2 : circleNegativeScalar t ^ 2 * circlePositiveScalar t ^ 2 = 1 := by
    rw [← mul_pow, mul_comm, circlePositiveScalar_mul_negative, one_pow]
  rw [pow_add]
  calc
    circlePositiveScalar t ^ a = 1 * circlePositiveScalar t ^ a := by ring
    _ = (circleNegativeScalar t ^ 2 * circlePositiveScalar t ^ 2) *
          circlePositiveScalar t ^ a := by rw [h2]
    _ = circleNegativeScalar t ^ 2 *
          (circlePositiveScalar t ^ a * circlePositiveScalar t ^ 2) := by ring

/-- The actual compact rotation commutes with the Cartan operator on the
two-string plane representation. -/
theorem planeDiscreteCompactAction_circle_H
    (k : ℕ) (hk : 0 < k) (t : ℝ) :
    (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)).comp
        (planeDiscreteH k) =
      (planeDiscreteH k).comp
        (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)) := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ c
  change (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)).comp
      (planeDiscreteH k) (Finsupp.single (s, n) c) =
    (planeDiscreteH k).comp
      (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t))
        (Finsupp.single (s, n) c)
  rw [← Finsupp.smul_single_one (s, n) c, map_smul, map_smul]
  congr 1
  cases s with
  | false =>
      change (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t))
          (planeDiscreteH k (planeDiscreteBasis false n)) =
        planeDiscreteH k
          ((planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t))
            (planeDiscreteBasis false n))
      simp only [planeDiscreteH_basis, map_smul,
        planeDiscreteCompactAction_negative_circle, smul_smul]
      rw [mul_comm]
  | true =>
      change (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t))
          (planeDiscreteH k (planeDiscreteBasis true n)) =
        planeDiscreteH k
          ((planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t))
            (planeDiscreteBasis true n))
      simp only [planeDiscreteH_basis, map_smul,
        planeDiscreteCompactAction_positive_circle, smul_smul]
      rw [mul_comm]

/-- The actual compact rotation scales the raising operator by its
weight-two character. -/
theorem planeDiscreteCompactAction_circle_E
    (k : ℕ) (hk : 0 < k) (t : ℝ) :
    (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)).comp
        (planeDiscreteE k) =
      (circlePositiveScalar t ^ 2) •
        (planeDiscreteE k).comp
          (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)) := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ c
  change (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)).comp
      (planeDiscreteE k) (Finsupp.single (s, n) c) =
    ((circlePositiveScalar t ^ 2) •
      (planeDiscreteE k).comp
        (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)))
        (Finsupp.single (s, n) c)
  rw [← Finsupp.smul_single_one (s, n) c, map_smul, map_smul]
  congr 1
  change (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t))
      (planeDiscreteE k (planeDiscreteBasis s n)) =
    (circlePositiveScalar t ^ 2) •
      planeDiscreteE k
        ((planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t))
          (planeDiscreteBasis s n))
  cases s with
  | true =>
      have ha : k + 2 * (n + 1) = (k + 2 * n) + 2 := by omega
      rw [planeDiscreteE_positive,
        planeDiscreteCompactAction_positive_circle,
        planeDiscreteCompactAction_positive_circle, map_smul,
        planeDiscreteE_positive, smul_smul, ha]
      change circlePositiveScalar t ^ (k + 2 * n + 2) •
          planeDiscreteBasis true (n + 1) =
        (circlePositiveScalar t ^ 2 * circlePositiveScalar t ^ (k + 2 * n)) •
          planeDiscreteBasis true (n + 1)
      rw [circlePositiveScalar_shift]
  | false =>
      cases n with
      | zero =>
          simp [planeDiscreteE_negative_zero,
            planeDiscreteCompactAction_negative_circle]
      | succ n =>
          have ha : k + 2 * (n + 1) = (k + 2 * n) + 2 := by omega
          rw [planeDiscreteE_negative_succ, map_smul,
            planeDiscreteCompactAction_negative_circle,
            planeDiscreteCompactAction_negative_circle, map_smul,
            planeDiscreteE_negative_succ, smul_smul, smul_smul, ha]
          rw [smul_smul]
          change (-((n + 1 : ℂ) * ((k : ℂ) + n)) *
              circleNegativeScalar t ^ (k + 2 * n)) •
                planeDiscreteBasis false n =
            ((circlePositiveScalar t ^ 2 *
              circleNegativeScalar t ^ (k + 2 * n + 2)) *
                -((n + 1 : ℂ) * ((k : ℂ) + n))) •
                  planeDiscreteBasis false n
          rw [← circleNegativeScalar_down_shift]
          ring

/-- The actual compact rotation scales the lowering operator by its
weight-minus-two character. -/
theorem planeDiscreteCompactAction_circle_F
    (k : ℕ) (hk : 0 < k) (t : ℝ) :
    (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)).comp
        (planeDiscreteF k) =
      (circleNegativeScalar t ^ 2) •
        (planeDiscreteF k).comp
          (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)) := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ c
  change (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)).comp
      (planeDiscreteF k) (Finsupp.single (s, n) c) =
    ((circleNegativeScalar t ^ 2) •
      (planeDiscreteF k).comp
        (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)))
        (Finsupp.single (s, n) c)
  rw [← Finsupp.smul_single_one (s, n) c, map_smul, map_smul]
  congr 1
  change (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t))
      (planeDiscreteF k (planeDiscreteBasis s n)) =
    (circleNegativeScalar t ^ 2) •
      planeDiscreteF k
        ((planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t))
          (planeDiscreteBasis s n))
  cases s with
  | false =>
      have ha : k + 2 * (n + 1) = (k + 2 * n) + 2 := by omega
      rw [planeDiscreteF_negative,
        planeDiscreteCompactAction_negative_circle,
        planeDiscreteCompactAction_negative_circle, map_smul,
        planeDiscreteF_negative, smul_smul, ha]
      change circleNegativeScalar t ^ (k + 2 * n + 2) •
          planeDiscreteBasis false (n + 1) =
        (circleNegativeScalar t ^ 2 * circleNegativeScalar t ^ (k + 2 * n)) •
          planeDiscreteBasis false (n + 1)
      rw [circleNegativeScalar_shift]
  | true =>
      cases n with
      | zero =>
          simp [planeDiscreteF_positive_zero,
            planeDiscreteCompactAction_positive_circle]
      | succ n =>
          have ha : k + 2 * (n + 1) = (k + 2 * n) + 2 := by omega
          rw [planeDiscreteF_positive_succ, map_smul,
            planeDiscreteCompactAction_positive_circle,
            planeDiscreteCompactAction_positive_circle, map_smul,
            planeDiscreteF_positive_succ, smul_smul, smul_smul, ha]
          rw [smul_smul]
          change (-((n + 1 : ℂ) * ((k : ℂ) + n)) *
              circlePositiveScalar t ^ (k + 2 * n)) •
                planeDiscreteBasis true n =
            ((circleNegativeScalar t ^ 2 *
              circlePositiveScalar t ^ (k + 2 * n + 2)) *
                -((n + 1 : ℂ) * ((k : ℂ) + n))) •
                  planeDiscreteBasis true n
          rw [← circlePositiveScalar_down_shift]
          ring

end ClassicalFPP.SectionFour.RealPlane

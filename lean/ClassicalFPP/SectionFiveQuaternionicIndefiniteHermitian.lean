import ClassicalFPP.SectionFiveQuaternionicRankOneGroup
import ClassicalFPP.SectionFiveQuaternionicGeneralEnd

/-! The quaternionic Hermitian form preserved by the rank-one group. -/

noncomputable section
open scoped Quaternion InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "V" => E × ℍ

theorem endQuaternionHermitian_self (z : E) :
    endQuaternionHermitian z z = ((‖z‖ ^ 2 : ℝ) : ℍ) := by
  calc
    endQuaternionHermitian z z = ((endQuaternionHermitian z z).re : ℍ) :=
      Quaternion.star_eq_self.mp (endQuaternionHermitian_star z z)
    _ = _ := by rw [endQuaternionHermitian_re, real_inner_self_eq_norm_sq]

theorem endQuaternionHermitian_right_second (q : ℍ) (z v : E) :
    endQuaternionHermitian z (endQuaternionScalarRight q v) = endQuaternionHermitian z v * q := by
  simp [endQuaternionHermitian, mul_assoc, Finset.sum_mul]

theorem endQuaternionScalarRight_norm_sq (q : ℍ) (z : E) :
    ‖endQuaternionScalarRight q z‖ ^ 2 = ‖z‖ ^ 2 * Quaternion.normSq q := by
  calc
    ‖endQuaternionScalarRight q z‖ ^ 2 =
        (endQuaternionHermitian (endQuaternionScalarRight q z) (endQuaternionScalarRight q z)).re := by
      rw [endQuaternionHermitian_re, real_inner_self_eq_norm_sq]
    _ = (star q * ((‖z‖ ^ 2 : ℝ) : ℍ) * q).re := by
      rw [endQuaternionHermitian_right, endQuaternionHermitian_right_second,
        endQuaternionHermitian_self, mul_assoc]
    _ = ‖z‖ ^ 2 * Quaternion.normSq q := by
      generalize ‖z‖ ^ 2 = r
      simp [Quaternion.re_mul, Quaternion.normSq_def']
      ring

def endQuaternionIndefiniteHermitian (v w : V) : ℍ :=
  endQuaternionHermitian v.1 w.1 - star v.2 * w.2

theorem endQuaternionIndefiniteHermitian_self (v : V) :
    endQuaternionIndefiniteHermitian v v = (endQuaternionIndefiniteNorm v : ℍ) := by
  simp [endQuaternionIndefiniteHermitian, endQuaternionHermitian_self,
    Quaternion.star_mul_self, endQuaternionIndefiniteNorm]

theorem endQuaternionIndefiniteHermitian_polar (v w : V) :
    (endQuaternionIndefiniteHermitian v w).re =
      (endQuaternionIndefiniteNorm (v + w) - endQuaternionIndefiniteNorm v -
        endQuaternionIndefiniteNorm w) / 2 := by
  simp only [endQuaternionIndefiniteHermitian, Quaternion.re_sub, endQuaternionHermitian_re,
    endQuaternion_real_inner, endQuaternionIndefiniteNorm, Prod.fst_add, Prod.snd_add,
    norm_add_sq_real, Quaternion.normSq_add, ← Quaternion.inner_def]
  ring

theorem endQuaternionIndefiniteHermitian_right (q : ℍ) (v w : V) :
    endQuaternionIndefiniteHermitian (endQuaternionIndefiniteRight q v) w =
      star q * endQuaternionIndefiniteHermitian v w := by
  simp [endQuaternionIndefiniteHermitian, endQuaternionIndefiniteRight,
    endQuaternionHermitian_right, star_mul, mul_sub, mul_assoc]

theorem endQuaternionIndefiniteHermitian_invariant (g : endQuaternionRankOneGroup d) (v w : V) :
    endQuaternionIndefiniteHermitian (g.val v) (g.val w) = endQuaternionIndefiniteHermitian v w := by
  have hr (v w : V) : (endQuaternionIndefiniteHermitian (g.val v) (g.val w)).re =
      (endQuaternionIndefiniteHermitian v w).re := by
    rw [endQuaternionIndefiniteHermitian_polar, endQuaternionIndefiniteHermitian_polar,
      ← map_add, g.property.2, g.property.2, g.property.2]
  have hq (q : ℍ) : (star q * endQuaternionIndefiniteHermitian (g.val v) (g.val w)).re =
      (star q * endQuaternionIndefiniteHermitian v w).re := by
    rw [← endQuaternionIndefiniteHermitian_right, ← g.property.1 q v, hr,
      endQuaternionIndefiniteHermitian_right]
  let t := endQuaternionIndefiniteHermitian (g.val v) (g.val w) - endQuaternionIndefiniteHermitian v w
  have ht : Quaternion.normSq t = 0 := by
    rw [← Quaternion.inner_self, ← endQuaternion_real_inner]
    change (star t * (endQuaternionIndefiniteHermitian (g.val v) (g.val w) -
      endQuaternionIndefiniteHermitian v w)).re = 0
    rw [mul_sub, Quaternion.re_sub, sub_eq_zero]
    exact hq t
  exact sub_eq_zero.mp (Quaternion.normSq_eq_zero.mp ht)

end ClassicalFPP.SectionFive

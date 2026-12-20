import ClassicalFPP.SectionFiveQuaternionicCompactL2

/-! Quaternionic linear isometries and their Hermitian pairing. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)

def endQuaternionScalarRight (q : ℍ) (z : E) : E :=
  endQuaternionTuple.symm (WithLp.toLp 2 (fun i : Fin d ↦ endQuaternion z i * q))

@[simp] theorem endQuaternionScalarRight_apply (q : ℍ) (z : E) (i : Fin d) :
    endQuaternion (endQuaternionScalarRight q z) i = endQuaternion z i * q := by
  rw [← endQuaternionTuple_apply]
  simp [endQuaternionScalarRight]

theorem endQuaternionScalarRight_unit (u : unitary ℍ) (z : E) :
    endQuaternionScalarRight (u : ℍ) z = endQuaternionRight u z := by
  apply endQuaternionTuple.injective
  apply PiLp.ext
  intro i
  simp

variable (d) in
def endQuaternionUnitaryGroup : Subgroup (E ≃ₗᵢ[ℝ] E) where
  carrier := {A | ∀ (q : ℍ) (z : E), A (endQuaternionScalarRight q z) = endQuaternionScalarRight q (A z)}
  one_mem' := by intro q z; rfl
  mul_mem' := by
    intro A B hA hB q z
    change A (B (endQuaternionScalarRight q z)) = endQuaternionScalarRight q (A (B z))
    rw [hB, hA]
  inv_mem' := by
    intro A hA q z
    apply A.injective
    change A (A.symm (endQuaternionScalarRight q z)) = A (endQuaternionScalarRight q (A.symm z))
    simpa using (hA q (A.symm z)).symm

theorem endQuaternionUnitaryGroup_commute (A : endQuaternionUnitaryGroup d)
    (u : unitary ℍ) (z : E) :
    A.val (endQuaternionRight u z) = endQuaternionRight u (A.val z) := by
  simpa only [endQuaternionScalarRight_unit] using A.property (u : ℍ) z

def endQuaternionHermitian (z w : E) : ℍ :=
  ∑ i, star (endQuaternion z i) * endQuaternion w i

theorem endQuaternion_real_inner (v w : ℍ) : (star v * w).re = inner ℝ v w := by
  simp [Quaternion.inner_def, Quaternion.re_mul]

theorem endQuaternionHermitian_re (z w : E) :
    (endQuaternionHermitian z w).re = inner ℝ z w := by
  change (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))
    (∑ i, star (endQuaternion z i) * endQuaternion w i) = _
  rw [map_sum]
  change (∑ i, (star (endQuaternion z i) * endQuaternion w i).re) = _
  simp_rw [endQuaternion_real_inner]
  rw [← (endQuaternionTuple (d := d)).inner_map_map z w, PiLp.inner_apply]
  rfl

theorem endQuaternionHermitian_right (q : ℍ) (z w : E) :
    endQuaternionHermitian (endQuaternionScalarRight q z) w = star q * endQuaternionHermitian z w := by
  simp [endQuaternionHermitian, star_mul, mul_assoc, Finset.mul_sum]

theorem endQuaternionHermitian_invariant (A : endQuaternionUnitaryGroup d) (z w : E) :
    endQuaternionHermitian (A.val z) (A.val w) = endQuaternionHermitian z w := by
  have hq (q : ℍ) : (star q * endQuaternionHermitian (A.val z) (A.val w)).re =
      (star q * endQuaternionHermitian z w).re := by
    rw [← endQuaternionHermitian_right, endQuaternionHermitian_re, ← A.property q z,
      A.val.inner_map_map, ← endQuaternionHermitian_re, endQuaternionHermitian_right]
  let t := endQuaternionHermitian (A.val z) (A.val w) - endQuaternionHermitian z w
  have ht : Quaternion.normSq t = 0 := by
    rw [← Quaternion.inner_self, ← endQuaternion_real_inner]
    change (star t * (endQuaternionHermitian (A.val z) (A.val w) - endQuaternionHermitian z w)).re = 0
    rw [mul_sub, Quaternion.re_sub, sub_eq_zero]
    exact hq t
  exact sub_eq_zero.mp (Quaternion.normSq_eq_zero.mp ht)

theorem endQuaternionHermitian_move (A : endQuaternionUnitaryGroup d) (z w : E) :
    endQuaternionHermitian (A.val.symm z) w = endQuaternionHermitian z (A.val w) := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (endQuaternionHermitian_invariant A (A.val.symm z) w).symm

end ClassicalFPP.SectionFive

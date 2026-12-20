import ClassicalFPP.SectionFourThresholdSelectedDatum

/-! Exact support and signs of the content threshold grading. -/
noncomputable section
set_option autoImplicit false
namespace ClassicalFPP.SectionFour

/-- The retained axes are exactly the contents at or above the absolute threshold. -/
theorem thresholdContentValue_nonzero_iff {h x : ℝ} (hh : 0 < h) :
    thresholdContentValue h x ≠ 0 ↔ h ≤ |x| :=
  thresholdContentValue_ne_zero_iff h x

/-- A negative threshold value is precisely the retained negative half. -/
theorem thresholdContentValue_negative_iff {h x : ℝ} (hh : 0 < h) :
    thresholdContentValue h x < 0 ↔ x ≤ -h := by
  unfold thresholdContentValue
  split_ifs <;> norm_num at * <;> linarith

/-- On every retained axis the threshold sign is the original content sign. -/
theorem thresholdContentValue_negative_of_nonzero {h x : ℝ} (hh : 0 < h)
    (hx : thresholdContentValue h x ≠ 0) :
    thresholdContentValue h x < 0 ↔ x < 0 := by
  rw [thresholdContentValue_negative_iff hh]
  constructor
  · intro hn; linarith
  · intro hn
    have ha := (thresholdContentValue_nonzero_iff hh).mp hx
    rw [abs_of_neg hn] at ha
    linarith

end ClassicalFPP.SectionFour

import ClassicalFPP.SectionSixLocalWall
import ClassicalFPP.SectionSixSphereEntry
import ClassicalFPP.SectionSixLineEntry
import ClassicalFPP.SectionSixPlaneEntry

/-! Coefficients on the second compact degree of every moving rank-one factor. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionSix.IntegralDatum.Wall

variable {R : IntegralDatum} {I : Finset (Fin R.f)}

/-- Matrix entries on the higher of the two possible degrees.
The constant phase of a compact identification is included in c. -/
def RaisedEntry (u b c : ℂ) : R.Wall I → Prop
  | .sum .. | .line .. => LineEntry u b c
  | .plane _ a _ _ => PlaneEntry (R.l a) u b c
  | .sphere .. => SphereEntry R.d u b c

theorem RaisedEntry.coefficient {w : R.Wall I} {u b c : ℂ} (h : w.RaisedEntry u b c)
    (hu : u + (w.threshold : ℂ) ≠ 0) :
    (u + (w.threshold : ℂ)) * c = (u - (w.threshold : ℂ)) * b := by
  cases w with
  | sum | line =>
    simp only [threshold, Complex.ofReal_one] at hu ⊢
    exact LineEntry.coefficient h hu
  | plane _ a _ _ =>
    simp only [threshold, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat] at hu ⊢
    exact PlaneEntry.coefficient h hu
  | sphere =>
    simp only [threshold, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    exact SphereEntry.coefficient h

end ClassicalFPP.SectionSix.IntegralDatum.Wall

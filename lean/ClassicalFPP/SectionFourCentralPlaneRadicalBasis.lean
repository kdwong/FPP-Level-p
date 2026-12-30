import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.PrescribedBasis
import ClassicalFPP.SectionFourCentralRadicalSpanning

/-! A basis of the actual relative nilradical indexed by its prescribed
positive plane roots. -/

noncomputable section

open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "I" => centralPairedFiberIndices n s
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "N" => centralOriginalCommonCartanRelativeData s hs hpos mu hmu hlen hform
local notation "C" => centralOriginalRadicalCoefficients s hs hpos mu hmu hlen hform
local notation "v" => (fun q : I ↦ centralOriginalPlaneRadicalVector s hs hpos mu hmu hlen hform q.val q.property)

theorem centralOriginalRadicalCoefficients_vector (r : I) : (C) (v r) = Pi.single r 1 := by
  have hF : centralOriginalRadicalFiberCoordinates s hs hpos mu hmu hlen hform (v r) =
      centralOrdinaryPositivePlaneFiber s hs r.val r.property := by
    apply (E).injective
    exact (centralOriginalRadicalFiberCoordinates_embedding s hs hpos mu hmu hlen hform _).trans
      (centralOriginalPlaneRadicalVector_embedding s hs hpos mu hmu hlen hform r.val r.property)
  ext q
  rw [centralOriginalRadicalCoefficients_apply, hF]
  have h := congrArg (fun X : planeLie ↦ planeIsotropicLieMatrix X 0 1)
    (centralOrdinaryPositivePlaneFiber_projection s hs q.val r.val q.property r.property)
  refine h.trans ?_
  by_cases hqr : q = r
  · subst q
    simp [planeIsotropicLieMatrix_E]
  · have hval : q.val ≠ r.val := fun he ↦ hqr (Subtype.ext he)
    simp only [if_neg hval, map_zero, Matrix.zero_apply, Pi.single_eq_of_ne hqr]

def centralOriginalRadicalFromCoordinates := axisExpansion (V := (N).radical.V) (v)

def centralOriginalRadicalCoordinateEquiv :=
  prescribedEquiv (C) (v) (centralOriginalRadicalCoefficients_vector s hs hpos mu hmu hlen hform)
    (centralOriginalPlaneRadicalVector_spans s hs hpos mu hmu hlen hform)

/-- The basis of positive root vectors on the paired planes. -/
def centralOriginalPlaneRadicalBasis :=
  prescribedBasis (C) (v) (centralOriginalRadicalCoefficients_vector s hs hpos mu hmu hlen hform)
    (centralOriginalPlaneRadicalVector_spans s hs hpos mu hmu hlen hform)

theorem centralOriginalPlaneRadicalBasis_apply (q : I) :
    centralOriginalPlaneRadicalBasis s hs hpos mu hmu hlen hform q = (v q) :=
  prescribedBasis_apply (C) (v) (centralOriginalRadicalCoefficients_vector s hs hpos mu hmu hlen hform)
    (centralOriginalPlaneRadicalVector_spans s hs hpos mu hmu hlen hform) q

end ClassicalFPP.SectionFour

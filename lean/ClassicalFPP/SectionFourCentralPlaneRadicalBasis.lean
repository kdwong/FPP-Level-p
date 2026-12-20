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

def centralOriginalRadicalFromCoordinates : (I → ℂ) →ₗ[ℂ] (N).radical.V where
  toFun c := ∑ q : I, c q • (v q)
  map_add' c d := by
    change (∑ q : I, (c q + d q) • (v q)) = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' z c := by
    change (∑ q : I, (z * c q) • (v q)) = z • ∑ q : I, c q • (v q)
    rw [Finset.smul_sum]
    simp only [smul_smul]

def centralOriginalRadicalCoordinateEquiv : (N).radical.V ≃ₗ[ℂ] (I → ℂ) where
  toLinearMap := (C)
  invFun := centralOriginalRadicalFromCoordinates s hs hpos mu hmu hlen hform
  left_inv x := (centralOriginalPlaneRadicalVector_spans s hs hpos mu hmu hlen hform x).symm
  right_inv c := by
    change (C) (∑ q : I, c q • (v q)) = c
    rw [map_sum]
    simp only [map_smul, centralOriginalRadicalCoefficients_vector]
    ext q
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

/-- The actual nilradical basis consists of precisely the prescribed
positive roots on the paired planes. -/
def centralOriginalPlaneRadicalBasis : Basis I ℂ (N).radical.V :=
  (Pi.basisFun ℂ I).map
    (centralOriginalRadicalCoordinateEquiv s hs hpos mu hmu hlen hform).symm

theorem centralOriginalPlaneRadicalBasis_apply (q : I) :
    centralOriginalPlaneRadicalBasis s hs hpos mu hmu hlen hform q = (v q) := by
  change (∑ r : I, (Pi.basisFun ℂ I q) r • (v r)) = (v q)
  simp [Pi.basisFun_apply, Pi.single_apply]

end ClassicalFPP.SectionFour

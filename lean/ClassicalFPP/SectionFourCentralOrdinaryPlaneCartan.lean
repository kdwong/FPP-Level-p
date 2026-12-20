import ClassicalFPP.SectionFourCentralOrdinaryPlaneCoordinates
import ClassicalFPP.SectionFourCentralRealSplitCoordinates
import ClassicalFPP.SectionFourCentralPairedCircleParameter
import ClassicalFPP.SectionFourCentralOrdinaryUniversalFibers

/-! Exact compact Cartan generators in the actual ordered plane frame. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "Idx" => Fin n ⊕ Fin n

/-- Every paired compact parameter is an exact plane rotation in the
real frame of the ordinary Levi. -/
theorem centralRealSplitCoordinates_parameter
    (l : Fin n → ℝ) (hl : ∀ i, l (centralPairedAxes s hs i) = -l i) :
    (centralRealSplitCoordinates s hs (originalNativeParameterElement n l)).val =
      Complex.I • (Matrix.fromBlocks
        (-(Matrix.diagonal l * centralPairedMatrix s hs)) 0 0
        (-(Matrix.diagonal l * centralPairedMatrix s hs))).map (algebraMap ℝ ℂ) := by
  let φ := algebraMap ℝ ℂ
  let C := (centralRealCartanChange s hs).val
  let D := ((centralRealCartanChange s hs)⁻¹).val
  let X := RealMixedCartan.compactElement (Matrix.diagonal l)
  have hr : D * X * C = Matrix.fromBlocks
      (-(Matrix.diagonal l * centralPairedMatrix s hs)) 0 0
      (-(Matrix.diagonal l * centralPairedMatrix s hs)) := by
    change ((RealMixedCartan.element (centralPairedMatrix s hs)
      (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs))⁻¹).val *
      RealMixedCartan.compactElement (Matrix.diagonal l) *
      (RealMixedCartan.element (centralPairedMatrix s hs)
        (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs)).val = _
    rw [RealMixedCartan.element_inverse]
    exact RealMixedCartan.conjugate_compact (centralPairedMatrix s hs) (Matrix.diagonal l)
      (centralPairedMatrix_square s hs)
      (centralPairedMatrix_diagonal_neg s hs l hl)
  rw [centralRealSplitCoordinates_matrix, originalNativeParameterElement,
    symplecticComplexification_tmul]
  change D.map φ * (Complex.I • X.map φ) * C.map φ = _
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, hr]

/-- The compact Cartan coordinate on a paired factor has exactly the
established H normalization, including its sign. -/
theorem centralOrdinaryPlaneLieProjection_parameter
    (l : Fin n → ℝ) (hl : ∀ i, l (centralPairedAxes s hs i) = -l i)
    (Z : OrdinaryInduction.SRV.elementCentralizer (centralRegularComplexSplit s hs))
    (hZ : Z.val = originalNativeParameterElement n l)
    (q : Fin (n - s)) (hq : q.val < s) :
    centralOrdinaryPlaneLieProjection s hs q hq
        ((centralRealOrdinaryLeviFiberLieEquiv s hs).symm Z) =
      (l (centralSplitAxisRepresentative s q) : ℂ) • planeH.val := by
  let F := (centralRealOrdinaryLeviFiberLieEquiv s hs).symm Z
  let a := centralSplitAxisRepresentative s q
  let e := centralOrdinaryPlaneIndex s hs q hq
  have ha : a.val < s := hq
  have har : n - s ≤ a.rev.val := by simp only [Fin.val_rev]; omega
  have ha' : centralPairedAxes s hs a = a.rev := by
    rw [centralPairedAxes_apply, if_pos (Or.inl ha)]
  have har' : centralPairedAxes s hs a.rev = a := by
    rw [centralPairedAxes_apply, if_pos (Or.inr har), Fin.rev_rev]
  have hne : a ≠ a.rev := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_rev] at hv
    omega
  have hlr : l a.rev = -l a := by rw [← ha']; exact hl a
  have hcoord := centralRealOrdinaryLeviFiberLieEquiv_coordinates s hs F
  have hF : (centralRealOrdinaryLeviFiberLieEquiv s hs) F = Z :=
    (centralRealOrdinaryLeviFiberLieEquiv s hs).apply_symm_apply Z
  rw [hF] at hcoord
  have hpar := centralRealSplitCoordinates_parameter s hs l hl
  have hblock : centralOrdinaryCompactFiberAssembly s hs F =
      Complex.I • (-(Matrix.diagonal l * centralPairedMatrix s hs)).map (algebraMap ℝ ℂ) := by
    ext i k
    have h := congrArg (fun Y : Matrix Idx Idx ℂ ↦ Y (.inl i) (.inl k)) hpar
    rw [← hZ, hcoord] at h
    exact h
  have hrestrict := centralOrdinaryCompactFiberAssembly_submatrix s hs F q
  ext i m
  have h := congrFun (congrFun hrestrict (e i)) (e m)
  change centralOrdinaryCompactFiberAssembly s hs F (e i).val (e m).val =
    F q (e i) (e m) at h
  change F q (e i) (e m) = _
  rw [← h, hblock]
  fin_cases i <;> fin_cases m <;>
    simp [e, centralOrdinaryPlaneIndex_zero, centralOrdinaryPlaneIndex_one,
      Matrix.diagonal_mul, centralPairedMatrix_entry, ha', har', a, hne, Ne.symm hne,
      hlr, planeH, Algebra.smul_def] <;> ring

theorem centralOrdinaryDerivedPlaneProjection_parameter
    (l : Fin n → ℝ) (hl : ∀ i, l (centralPairedAxes s hs i) = -l i)
    (Z : OrdinaryInduction.SRV.elementCentralizer (centralRegularComplexSplit s hs))
    (hZ : Z.val = originalNativeParameterElement n l)
    (q : Fin (n - s)) (hq : q.val < s) :
    centralOrdinaryDerivedPlaneProjection s hs q hq
        ((centralRealOrdinaryLeviFiberLieEquiv s hs).symm Z) =
      (l (centralSplitAxisRepresentative s q) : ℂ) • planeH := by
  change planeTracelessProjection
    (centralOrdinaryPlaneLieProjection s hs q hq
      ((centralRealOrdinaryLeviFiberLieEquiv s hs).symm Z)) = _
  rw [centralOrdinaryPlaneLieProjection_parameter s hs l hl Z hZ q hq, map_smul]
  congr 1
  apply Subtype.ext
  ext i k
  fin_cases i <;> fin_cases k <;> simp [planeTracelessProjection, planeH]

end ClassicalFPP.SectionFour

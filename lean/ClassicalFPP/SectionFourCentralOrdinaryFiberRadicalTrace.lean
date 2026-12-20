import ClassicalFPP.SectionFourCentralOrdinaryPlaneTrace
import ClassicalFPP.SectionFourCentralRadicalTrace

/-! Trace equations on the individual actual ordinary-Levi fibers of
the original positive radical. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "L" => centralOrdinaryFiberLieAlgebras s hs
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "ZL" => OrdinaryInduction.SRV.elementCentralizer (centralRegularComplexSplit s hs)

theorem centralOrdinaryMatrixAt_commutes (Z : ZL) (q : Fin (n - s))
    (C : Matrix {i : Fin n // centralSplitAxis s hs i = q}
      {i : Fin n // centralSplitAxis s hs i = q} ℂ)
    (hC : ⁅((E).symm Z) q, C⁆ = 0) :
    ⁅Z.val, centralOrdinaryMatrixAt s hs q C⁆ = 0 := by
  let F : L := Pi.single q C
  let Y := (E).symm Z
  have hbr : ⁅Y, F⁆ = 0 := by
    funext t
    by_cases ht : t = q
    · subst t
      change ⁅Y q, F q⁆ = 0
      simpa only [F, Pi.single_eq_same] using hC
    · change ⁅Y t, F t⁆ = 0
      simp only [F, Pi.single_eq_of_ne ht, lie_zero]
  have h := congrArg (fun X : L ↦ ((E) X).val) hbr
  rw [(E).map_lie, (E).apply_symm_apply, map_zero] at h
  exact h

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

theorem centralOriginalRadical_fiber_trace
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hc : signedContent mu ≠ 0)
    (Z : ZL) (hZ : Z.val = originalNativeParameterElement n (signedContent mu))
    (q : Fin (n - s))
    (C : Matrix {i : Fin n // centralSplitAxis s hs i = q}
      {i : Fin n // centralSplitAxis s hs i = q} ℂ)
    (hC : ⁅((E).symm Z) q, C⁆ = 0)
    (F : L) (hF : ((E) F).val ∈ (originalContentParabolic n mu hmu hc).u) :
    Matrix.trace (C * F q) = 0 := by
  have hcomm : ⁅originalNativeParameterElement n (signedContent mu),
      centralOrdinaryMatrixAt s hs q C⁆ = 0 := by
    rw [← hZ]
    exact centralOrdinaryMatrixAt_commutes s hs Z q C hC
  have hz := centralOriginalRadical_trace_commuting s hs mu hmu hc
    (centralOrdinaryMatrixAt s hs q C) hcomm ⟨((E) F).val, hF⟩
  have ht := centralOrdinaryMatrixAt_trace s hs q C F
  rw [hz] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (by norm_num)

theorem centralOriginalRadical_fiber_trace_one
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hc : signedContent mu ≠ 0)
    (Z : ZL) (hZ : Z.val = originalNativeParameterElement n (signedContent mu))
    (F : L) (hF : ((E) F).val ∈ (originalContentParabolic n mu hmu hc).u)
    (q : Fin (n - s)) : Matrix.trace (F q) = 0 := by
  have hC : ⁅((E).symm Z) q,
      (1 : Matrix {i : Fin n // centralSplitAxis s hs i = q}
        {i : Fin n // centralSplitAxis s hs i = q} ℂ)⁆ = 0 := by
    simp only [Ring.lie_def, Matrix.mul_one, Matrix.one_mul, sub_self]
  simpa only [Matrix.one_mul] using
    centralOriginalRadical_fiber_trace s hs mu hmu hc Z hZ q 1 hC F hF

theorem centralOriginalRadical_paired_Cartan_trace
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hc : signedContent mu ≠ 0)
    {j b : ℕ} (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (Z : ZL) (hZ : Z.val = originalNativeParameterElement n (signedContent mu))
    (F : L) (hF : ((E) F).val ∈ (originalContentParabolic n mu hmu hc).u)
    (q : Fin (n - s)) (hq : q.val < s) :
    Matrix.trace (planeH.val * centralOrdinaryPlaneLieProjection s hs q hq F) = 0 := by
  let e := centralOrdinaryPlaneIndex s hs q hq
  let R := Matrix.reindexRingEquiv ℂ e.symm
  let C := R.symm planeH.val
  have hy : R (((E).symm Z) q) = (1 / 2 : ℂ) • planeH.val := by
    have h := centralOrdinaryPlaneLieProjection_parameter s hs (signedContent mu)
      (central_normal_content_paired_neg s hs mu hlen hform) Z hZ q hq
    have hq' : (centralSplitAxisRepresentative s q).val < s := hq
    rw [central_normal_signedContent mu hlen hform, if_pos hq'] at h
    norm_num at h ⊢
    exact h
  have hC : ⁅((E).symm Z) q, C⁆ = 0 := by
    apply R.injective
    change R ((((E).symm Z) q) * C - C * (((E).symm Z) q)) = R 0
    rw [map_sub, map_mul, map_mul, hy, R.apply_symm_apply, map_zero]
    simp only [Matrix.smul_mul, Matrix.mul_smul, sub_self]
  have ht := centralOriginalRadical_fiber_trace s hs mu hmu hc Z hZ q C hC F hF
  calc
    Matrix.trace (planeH.val * centralOrdinaryPlaneLieProjection s hs q hq F) =
        Matrix.trace (R (C * F q)) := by rw [map_mul, R.apply_symm_apply]; rfl
    _ = Matrix.trace (C * F q) := e.sum_comp (fun i ↦ (C * F q) i i)
    _ = 0 := ht

end ClassicalFPP.SectionFour

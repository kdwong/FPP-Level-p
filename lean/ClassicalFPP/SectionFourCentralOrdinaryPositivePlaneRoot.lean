import ClassicalFPP.SectionFourCentralParabolicTrace
import ClassicalFPP.SectionFourCentralOrdinaryPlaneCartan

/-! The positive plane root lies in the positive original grading
eigenspace, with the same original real-frame normalization. -/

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
local notation "L" => centralOrdinaryFiberLieAlgebras s hs
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs

/-- The positive root element on a single actual paired plane. -/
def centralOrdinaryPositivePlaneFiber (q : Fin (n - s)) (hq : q.val < s) : L :=
  Pi.single q ((Matrix.reindexLieEquiv (centralOrdinaryPlaneIndex s hs q hq).symm).symm
    planeE.val)

def centralOrdinaryPositivePlaneRoot (q : Fin (n - s)) (hq : q.val < s) : g :=
  ((E) (centralOrdinaryPositivePlaneFiber s hs q hq)).val

variable {j b : ℕ} (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform

include hpos hmu hlen hform

theorem centralOrdinaryPositivePlaneRoot_grading
    (q : Fin (n - s)) (hq : q.val < s) :
    ⁅originalNativeParameterElement n (signedContent mu),
      centralOrdinaryPositivePlaneRoot s hs q hq⁆ =
      centralOrdinaryPositivePlaneRoot s hs q hq := by
  let H : (G).cartan := ⟨originalNativeParameterElement n (signedContent mu),
    centralParameter_mem_commonCartan s hs _
      (central_normal_content_paired_neg s hs mu hlen hform)⟩
  let Z : (G).levi := LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H
  let Y := (E).symm Z
  let P := centralOrdinaryPositivePlaneFiber s hs q hq
  let e : Matrix {i : Fin n // centralSplitAxis s hs i = q}
      {i : Fin n // centralSplitAxis s hs i = q} ℂ ≃ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.reindexLieEquiv (centralOrdinaryPlaneIndex s hs q hq).symm
  have hPq : P q = e.symm planeE.val := Pi.single_eq_same q _
  have hYq : e (Y q) = (1 / 2 : ℂ) • planeH.val := by
    have h := centralOrdinaryPlaneLieProjection_parameter s hs (signedContent mu)
      (central_normal_content_paired_neg s hs mu hlen hform) Z rfl q hq
    have hl : signedContent mu (centralSplitAxisRepresentative s q) = 1 / 2 := by
      have hq' : (centralSplitAxisRepresentative s q).val < s := hq
      rw [central_normal_signedContent mu hlen hform, if_pos hq']
    change e (Y q) = (signedContent mu (centralSplitAxisRepresentative s q) : ℂ) • planeH.val at h
    rw [hl] at h
    norm_num at h ⊢
    exact h
  have hbr : ⁅Y, P⁆ = P := by
    funext t
    by_cases ht : t = q
    · subst t
      apply e.injective
      change e ⁅Y q, P q⁆ = e (P q)
      rw [e.map_lie, hPq, e.apply_symm_apply, hYq, smul_lie]
      have hh : ⁅planeH.val, planeE.val⁆ = (2 : ℂ) • planeE.val :=
        congrArg Subtype.val (plane_sl2.lie_h_e_smul ℂ)
      rw [hh, smul_smul]
      norm_num
    · have hp : P t = 0 := by simp only [P, centralOrdinaryPositivePlaneFiber,
        Pi.single_eq_of_ne ht]
      change ⁅Y t, P t⁆ = P t
      rw [hp, lie_zero]
  have h := congrArg (fun F : L ↦ ((E) F).val) hbr
  rw [(E).map_lie, (E).apply_symm_apply] at h
  exact h

theorem centralOriginalParabolic_positivePlane_trace
    (q : Fin (n - s)) (hq : q.val < s)
    (X : (originalContentParabolic n mu hmu
      (central_signedContent_ne_zero s hpos mu hlen hform)).q) :
    Matrix.trace (centralRealSplitMatrixLinear s hs
        (centralOrdinaryPositivePlaneRoot s hs q hq) *
      centralRealSplitMatrixLinear s hs X.val) = 0 := by
  apply centralOriginalParabolic_trace_positive s hs mu hmu
    (central_signedContent_ne_zero s hpos mu hlen hform) _ 1 (by norm_num)
  simpa only [Complex.ofReal_one, one_smul] using
    centralOrdinaryPositivePlaneRoot_grading s hs hpos mu hmu hlen hform q hq

end ClassicalFPP.SectionFour

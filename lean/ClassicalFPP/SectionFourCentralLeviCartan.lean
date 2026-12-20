import ClassicalFPP.SectionFourCentralJointWeights
import ClassicalFPP.OrdinaryComparisonGeometry
import ClassicalFPP.SectionFourOriginalGradedLevi
import ClassicalFPP.SectionFourOriginalContentParabolic

/-! The common Cartan as the joint centralizer of the actual split
grading and compact content parameter. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

def centralRegularSplitFunction : centralSplitFunctions s hs :=
  ⟨centralRegularSplitCoefficient s hs, centralRegularSplitCoefficient_paired s hs⟩

/-- The chosen positive regular element of the actual real split
subalgebra. -/
def centralRegularRealSplit : LieAlgebra.Symplectic.sp (Fin n) ℝ :=
  centralRealSplitLinear s hs (centralRegularSplitFunction s hs)

def centralRegularComplexSplit : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ :=
  (1 : ℂ) ⊗ₜ[ℝ] centralRegularRealSplit s hs

private def splitWeights : Fin n ⊕ Fin n → ℂ :=
  Sum.elim (fun i ↦ ((centralRegularSplitCoefficient s hs i : ℝ) : ℂ))
    (fun i ↦ -((centralRegularSplitCoefficient s hs i : ℝ) : ℂ))

private def contentWeights (mu : Fin n → ℤ) : Fin n ⊕ Fin n → ℂ :=
  Sum.elim (fun i ↦ ((signedContent mu i : ℝ) : ℂ))
    (fun i ↦ -((signedContent mu i : ℝ) : ℂ))

private theorem split_coordinates :
    (centralCommonCoordinates s hs (centralRegularComplexSplit s hs)).val =
      Matrix.diagonal (splitWeights s hs) := by
  rw [centralRegularComplexSplit, centralRegularRealSplit,
    centralCommonCoordinates_realSplit]
  simp only [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  rfl

private theorem compact_coordinates {j b : ℕ} (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    (centralCommonCoordinates s hs (originalNativeParameterElement n
      (fun i ↦ signedContent mu i))).val = Matrix.diagonal (contentWeights mu) := by
  rw [centralCommonCoordinates_parameter s hs _
    (central_normal_content_paired_neg s hs mu hlen hform)]
  simp only [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  rfl

/-- The actual common Cartan is exactly the joint centralizer of the
regular real split element and the original compact content parameter.
Consequently, the parabolic Levi and the ordinary Levi meet in this
Cartan once each is identified with its defining centralizer. -/
theorem central_joint_centralizer_iff_commonCartan {j b : ℕ} (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :
    (⁅centralRegularComplexSplit s hs, X⁆ = 0 ∧
      ⁅originalNativeParameterElement n (fun i ↦ signedContent mu i), X⁆ = 0) ↔
        X ∈ centralCommonCartan s hs := by
  let C := centralCommonCoordinates s hs
  let V := splitWeights s hs
  let W := contentWeights mu
  have hsep : MixedCartanJointCentralizer.Separates V W :=
    central_signed_joint_separates s hs mu hlen hform
  have hV : (C (centralRegularComplexSplit s hs)).val = Matrix.diagonal V :=
    split_coordinates s hs
  have hW : (C (originalNativeParameterElement n (fun i ↦ signedContent mu i))).val =
      Matrix.diagonal W := compact_coordinates s hs mu hlen hform
  have hcommute (H : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
      (v : Fin n ⊕ Fin n → ℂ) (hH : (C H).val = Matrix.diagonal v) :
      ⁅H, X⁆ = 0 ↔
        (C X).val * Matrix.diagonal v = Matrix.diagonal v * (C X).val := by
    constructor
    · intro h
      have he := congrArg (fun Y : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ ↦ (C Y).val) h
      change (C ⁅H, X⁆).val = (C (0 : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)).val at he
      rw [C.map_lie] at he
      have hzero : C (0 : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) = 0 :=
        map_zero C
      rw [hzero] at he
      change (C H).val * (C X).val - (C X).val * (C H).val = 0 at he
      rw [hH] at he
      exact (sub_eq_zero.mp he).symm
    · intro h
      apply C.injective
      apply Subtype.ext
      change (C ⁅H, X⁆).val = (C (0 : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)).val
      rw [C.map_lie]
      have hzero : C (0 : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) = 0 :=
        map_zero C
      rw [hzero]
      change (C H).val * (C X).val - (C X).val * (C H).val = 0
      rw [hH]
      exact sub_eq_zero.mpr h.symm
  change (_ ∧ _) ↔ (C X).val.IsDiag
  rw [hcommute _ V hV, hcommute _ W hW]
  exact MixedCartanJointCentralizer.joint_commute_iff_isDiag V W hsep (C X).val

/-- The common Cartan is the intersection of the actual compact-parameter
Levi and the actual centralizer of the regular real split element. -/
theorem centralCommonCartan_eq_Levi_inf_centralizer {j b : ℕ} (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    centralCommonCartan s hs =
      originalGradedLevi n (fun i ↦ signedContent mu i) ⊓
        OrdinaryInduction.SRV.elementCentralizer (centralRegularComplexSplit s hs) := by
  ext X
  change X ∈ centralCommonCartan s hs ↔
    (X ∈ originalRotationLeviLie n (fun i ↦ signedContent mu i) ∧
      ⁅centralRegularComplexSplit s hs, X⁆ = 0)
  rw [← originalNativeParameterElement_centralizer]
  constructor
  · intro h
    obtain ⟨hsplit, hcompact⟩ :=
      (central_joint_centralizer_iff_commonCartan s hs mu hlen hform X).mpr h
    exact ⟨hcompact, hsplit⟩
  · rintro ⟨hcompact, hsplit⟩
    exact (central_joint_centralizer_iff_commonCartan s hs mu hlen hform X).mp
      ⟨hsplit, hcompact⟩

/-- A nonempty collection of paired planes makes the compact content
parameter nonzero, so the original parabolic is proper. -/
theorem central_signedContent_ne_zero {j b : ℕ} (hpos : 0 < s) (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    signedContent mu ≠ 0 := by
  intro he
  have hn : 0 < n := by omega
  let i : Fin n := ⟨0, hn⟩
  have hv : signedContent mu i = (1 / 2 : ℝ) := by
    rw [central_normal_signedContent mu hlen hform i]
    simp [i, hpos]
  have hz := congrFun he i
  simp [hv] at hz

/-- The exact Cartan-intersection condition for the original
θ-stable parabolic attached to the prescribed compact weight. -/
theorem centralCommonCartan_eq_actual_Levi_inf {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    centralCommonCartan s hs =
      (originalContentParabolic n mu hmu
        (central_signedContent_ne_zero s hpos mu hlen hform)).l ⊓
        OrdinaryInduction.SRV.elementCentralizer (centralRegularComplexSplit s hs) := by
  exact centralCommonCartan_eq_Levi_inf_centralizer s hs mu hlen hform

/-- The chosen regular real split element lies in the actual original
Levi of the prescribed θ-stable parabolic. -/
theorem centralRegularSplit_in_actual_Levi {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    centralRegularComplexSplit s hs ∈
      (originalContentParabolic n mu hmu
        (central_signedContent_ne_zero s hpos mu hlen hform)).l := by
  have h := centralRealSplit_mem_commonCartan s hs (centralRegularSplitFunction s hs)
  change centralRegularComplexSplit s hs ∈ centralCommonCartan s hs at h
  rw [centralCommonCartan_eq_actual_Levi_inf s hs hpos mu hmu hlen hform] at h
  exact h.1

end ClassicalFPP.SectionFour

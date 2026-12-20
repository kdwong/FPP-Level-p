import ClassicalFPP.SectionFourMovingSignEvaluation
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The moving-line direction as a central character on the larger Levi. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

section Grading

variable {r s : ℕ} (hs : 2 * s ≤ r)
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "Φ" => centralRealSplitCoordinates s hs
local notation "I" => Fin r ⊕ Fin r

private def movingAxisSet (E : Finset Line) : Finset (Fin r) :=
  E.map (signOrdinaryLineAxis s hs)

private def movingAxisIndicator (E : Finset Line) (i : Fin r) : ℂ :=
  if i ∈ movingAxisSet hs E then 1 else 0

/-- The grading element has eigenvalue one on the positive moving
axes, minus one on their symplectic partners, and zero elsewhere. -/
def centralMovingLineGrading (E : Finset Line) : g :=
  (Φ).symm (symplecticLevi (Matrix.diagonal (movingAxisIndicator hs E)))

/-- The Levi algebra for the moving block is the centralizer of this
grading. Its positive eigenspace is the general linear moving block. -/
abbrev centralMovingLineLevi (E : Finset Line) : LieSubalgebra ℂ g :=
  OrdinaryInduction.SRV.elementCentralizer (centralMovingLineGrading hs E)

/-- The projection onto the positive moving axes in the mixed frame. -/
def centralMovingBlockProjection (E : Finset Line) : Matrix I I ℂ :=
  Matrix.diagonal (Sum.elim (movingAxisIndicator hs E) (fun _ ↦ 0))

private theorem movingGrading_matrix (E : Finset Line) :
    ((Φ) (centralMovingLineGrading hs E)).val =
      Matrix.diagonal (Sum.elim (movingAxisIndicator hs E) (fun i ↦ -movingAxisIndicator hs E i)) := by
  rw [centralMovingLineGrading, (Φ).apply_symm_apply]
  change symplecticLeviMatrix (Matrix.diagonal (movingAxisIndicator hs E)) = _
  simp only [symplecticLeviMatrix, Matrix.diagonal_transpose, Matrix.diagonal_neg,
    Matrix.fromBlocks_diagonal]

/-- The split coordinate function that is one on the moving lines and
zero on all other factors. -/
def centralMovingLineSplitFunctions (E : Finset Line) : centralSplitFunctions s hs :=
  (centralSplitFunctionEquiv s hs).symm
    (fun q ↦ if q ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩ then 1 else 0)

private theorem movingSplitFunctions_apply (E : Finset Line) (i : Fin r) :
    ((centralMovingLineSplitFunctions hs E).val i : ℂ) = movingAxisIndicator hs E i := by
  have hmem : centralSplitAxis s hs i ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩ ↔
      i ∈ movingAxisSet hs E := by
    simp only [movingAxisSet, Finset.mem_map]
    constructor
    · rintro ⟨q, hq, h⟩
      rcases (centralSplitAxis_eq_iff s hs q.val i).mp h.symm with he | ⟨hlt, _⟩
      · exact ⟨q, hq, he.symm⟩
      · exact (not_lt_of_ge q.property hlt).elim
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, ((centralSplitAxis_eq_iff s hs q.val _).mpr (Or.inl rfl)).symm⟩
  change Complex.ofReal (if centralSplitAxis s hs i ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩
    then 1 else 0) = _
  unfold movingAxisIndicator
  by_cases hi : i ∈ movingAxisSet hs E
  · simp only [if_pos (hmem.mpr hi), if_pos hi, Complex.ofReal_one]
  · simp only [if_neg (fun h ↦ hi (hmem.mp h)), if_neg hi, Complex.ofReal_zero]

/-- The moving grading is the scalar extension of the original real
split element obtained by assigning one to the moving lines. -/
theorem centralMovingLineGrading_eq_realSplit (E : Finset Line) :
    centralMovingLineGrading hs E =
      (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs (centralMovingLineSplitFunctions hs E) := by
  apply (Φ).injective
  apply Subtype.ext
  change ((Φ) (centralMovingLineGrading hs E)).val =
    ((Φ) ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs (centralMovingLineSplitFunctions hs E))).val
  rw [centralRealSplitCoordinates_split, centralMovingLineGrading, (Φ).apply_symm_apply]
  change symplecticLeviMatrix (Matrix.diagonal (movingAxisIndicator hs E)) = _
  simp only [symplecticLeviMatrix, Matrix.diagonal_transpose, movingSplitFunctions_apply]

private theorem movingProjection_polynomial (E : Finset Line) :
    let D := ((Φ) (centralMovingLineGrading hs E)).val
    centralMovingBlockProjection hs E = (2 : ℂ)⁻¹ • (D * D + D) := by
  intro D
  rw [show D = _ from movingGrading_matrix hs E, Matrix.diagonal_mul_diagonal']
  ext i j
  by_cases hij : i = j
  · subst j
    cases i with
    | inl i => by_cases h : i ∈ movingAxisSet hs E <;> norm_num [centralMovingBlockProjection, movingAxisIndicator, h]
    | inr i => by_cases h : i ∈ movingAxisSet hs E <;> norm_num [centralMovingBlockProjection, movingAxisIndicator, h]
  · simp [centralMovingBlockProjection, Matrix.diagonal_apply_ne _ hij]

private theorem movingProjection_trace (E : Finset Line) (Y : Matrix I I ℂ) :
    Matrix.trace (centralMovingBlockProjection hs E * Y) =
      ∑ q ∈ E, Y (.inl (signOrdinaryLineAxis s hs q)) (.inl (signOrdinaryLineAxis s hs q)) := by
  simp only [Matrix.trace, Matrix.diag_apply, centralMovingBlockProjection, Matrix.diagonal_mul,
    Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [movingAxisIndicator, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  rw [show Finset.univ.filter (fun i ↦ i ∈ movingAxisSet hs E) = movingAxisSet hs E by ext; simp]
  exact Finset.sum_map E (signOrdinaryLineAxis s hs) _

/-- The positive moving block defines a trace character on the larger Levi.
It vanishes on the derived algebra of that Levi. -/
theorem centralMovingBlockTrace_zero_on_derived (E : Finset Line)
    (Y : centralMovingLineLevi hs E)
    (hY : Y ∈ LieAlgebra.derivedSeries ℂ (centralMovingLineLevi hs E) 1) :
    Matrix.trace (centralMovingBlockProjection hs E * ((Φ) Y.val).val) = 0 := by
  let L := centralMovingLineLevi hs E
  let f : L →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap I ℂ ℂ).comp
      ((LinearMap.mulLeft ℂ (centralMovingBlockProjection hs E)).comp
        (((LieAlgebra.Symplectic.sp (Fin r) ℂ).incl.toLinearMap).comp
          ((Φ).toLinearMap.comp L.incl.toLinearMap)))
  have hbr (U V : L) : f ⁅U, V⁆ = 0 := by
    let D := ((Φ) (centralMovingLineGrading hs E)).val
    let X := ((Φ) U.val).val
    let Y := ((Φ) V.val).val
    let M := centralMovingBlockProjection hs E
    have hU := U.property
    change ⁅centralMovingLineGrading hs E, U.val⁆ = 0 at hU
    have h := congrArg (fun a : g ↦ ((Φ) a).val) hU
    rw [(Φ).map_lie, map_zero] at h
    change D * X - X * D = 0 at h
    have hDX : D * X = X * D := sub_eq_zero.mp h
    have hMX : M * X = X * M := by
      change centralMovingBlockProjection hs E * X = X * centralMovingBlockProjection hs E
      rw [movingProjection_polynomial hs E]
      change ((2 : ℂ)⁻¹ • (D * D + D)) * X = X * ((2 : ℂ)⁻¹ • (D * D + D))
      rw [smul_mul_assoc, mul_smul_comm, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc D D X, hDX, ← Matrix.mul_assoc D X D, hDX, Matrix.mul_assoc X D D]
    change Matrix.trace (M * ((Φ) ⁅U.val, V.val⁆).val) = 0
    rw [(Φ).map_lie]
    change Matrix.trace (M * (X * Y - Y * X)) = 0
    rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
    calc
      Matrix.trace (M * (X * Y)) = Matrix.trace ((X * M) * Y) := by
        rw [← Matrix.mul_assoc, hMX]
      _ = Matrix.trace (M * (Y * X)) := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm X, Matrix.mul_assoc]
  have hspan : Y ∈ Submodule.span ℂ {v : L | ∃ a b : L, ⁅a, b⁆ = v} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq]
    exact hY
  change f Y = 0
  clear hY
  induction hspan using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, b, rfl⟩ := hv
    exact hbr a b
  | zero => exact map_zero f
  | add a b _ _ ha hb => simp only [map_add, ha, hb, add_zero]
  | smul a b _ hb => simp only [map_smul, hb, smul_zero]

/-- The sum of the split diagonal coordinates on the moving lines
vanishes on the derived algebra of the moving-block Levi. -/
theorem centralMovingLineSum_zero_on_derived (E : Finset Line)
    (Y : centralMovingLineLevi hs E)
    (hY : Y ∈ LieAlgebra.derivedSeries ℂ (centralMovingLineLevi hs E) 1) :
    ∑ q ∈ E, ((Φ) Y.val).val (.inl (signOrdinaryLineAxis s hs q))
      (.inl (signOrdinaryLineAxis s hs q)) = 0 :=
  (movingProjection_trace hs E ((Φ) Y.val).val).symm.trans
    (centralMovingBlockTrace_zero_on_derived hs E Y hY)

end Grading

section Centrality

variable {m s j b : ℕ} (hs : 2 * s ≤ m + 1) (hpos : 0 < s)
  (η : Fin (m + 1) → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = m + 1)
  (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
private local instance (n : ℕ) : Module.Finite ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  inferInstance

local notation "r" => m + 1
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "Φ" => centralRealSplitCoordinates s hs
local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η

/-- The original ordinary Levi is contained in the Levi of the moving
block. The moving grading lies in the split part of the common Cartan. -/
theorem centralMovingLineLevi_contains_original (E : Finset Line) :
    (G).levi ≤ centralMovingLineLevi hs E := by
  intro Y hY
  let H := centralOriginalRealSplitElement s hs hpos η hη hlen hform
    (centralMovingLineSplitFunctions hs E)
  have hH : H.val.val = centralMovingLineGrading hs E :=
    (centralMovingLineGrading_eq_realSplit hs E).symm
  have hθ : (G).thetaCartan H.val = -H.val := by
    have h := Module.End.mem_eigenspace_iff.mp H.property
    change (G).thetaCartan H.val = (-1 : ℂ) • H.val at h
    rwa [neg_one_smul] at h
  change ⁅centralMovingLineGrading hs E, Y⁆ = 0
  rw [← hH]
  exact (G).split_central ⟨Y, hY⟩ H.val hθ

end Centrality

end ClassicalFPP.SectionFour

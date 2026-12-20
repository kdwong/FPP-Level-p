import ClassicalFPP.SectionFourCentralOrdinaryLieFibers
import ClassicalFPP.SectionFourCentralOrdinaryCartanPointwise

/-! Ordinary-Levi coordinates in the same real frame as its compact factors. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "sp" => LieAlgebra.Symplectic.sp (Fin n) ℂ
local notation "Idx" => Fin n ⊕ Fin n
local notation "E" => MixedCartanCoordinates.complexifyGroup (centralRealCartanChange s hs)
local notation "L" => OrdinaryInduction.SRV.elementCentralizer
  (centralRegularComplexSplit s hs)

@[instance_reducible] private def centralRealSplitChangeInvertible : Invertible (E).val :=
  invertibleOfLeftInverse _ ((E)⁻¹).val
    (congrArg Subtype.val (inv_mul_cancel (E)))

/-- The complexified real symplectic Lie algebra in the same real
mixed-Cartan frame used for the compact orthogonal fiber factors. -/
def centralRealSplitCoordinates : g ≃ₗ⁅ℂ⁆ sp :=
  symplecticComplexification.trans
    (SectionSix.orthogonalFormCongruence (Matrix.J (Fin n) ℂ)
      (Matrix.J (Fin n) ℂ) (E).val (centralRealSplitChangeInvertible s hs)
      (SymplecticGroup.mem_iff'.mp (E).property))

theorem centralRealSplitCoordinates_matrix (X : g) :
    (centralRealSplitCoordinates s hs X).val =
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ) *
        (symplecticComplexification X).val *
          (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ) := by
  have h := SectionSix.orthogonalFormCongruence_val_of_inverse
    (Matrix.J (Fin n) ℂ) (Matrix.J (Fin n) ℂ) (E).val
    (centralRealSplitChangeInvertible s hs)
    (SymplecticGroup.mem_iff'.mp (E).property) ((E)⁻¹).val
    (congrArg Subtype.val (inv_mul_cancel (E))) (symplecticComplexification X)
  change (centralRealSplitCoordinates s hs X).val =
    ((E)⁻¹).val * (symplecticComplexification X).val * (E).val at h
  rw [← map_inv MixedCartanCoordinates.complexifyGroup] at h
  exact h

theorem centralRealSplitCoordinates_split (d : centralSplitFunctions s hs) :
    (centralRealSplitCoordinates s hs
      ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)).val =
        Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (d.val i : ℂ))) 0 0
          (-Matrix.diagonal (fun i ↦ (d.val i : ℂ))) := by
  rw [centralRealSplitCoordinates_matrix, symplecticComplexification_tmul, one_smul]
  change ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ) *
    (centralRealSplitLinear s hs d).val.map (algebraMap ℝ ℂ) *
      (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ) = _
  have hC := congrArg Subtype.val (inv_mul_cancel (centralRealCartanChange s hs))
  change ((centralRealCartanChange s hs)⁻¹).val *
    (centralRealCartanChange s hs).val = 1 at hC
  have hsplit : (centralRealSplitLinear s hs d).val =
      (centralRealCartanChange s hs).val *
        RealMixedCartan.splitDiagonal (Matrix.diagonal d.val) *
          ((centralRealCartanChange s hs)⁻¹).val :=
    (centralRealCartanChange_split s hs d.val d.property).symm
  rw [hsplit, ← Matrix.map_mul, ← Matrix.map_mul]
  have he : ((centralRealCartanChange s hs)⁻¹).val *
      ((centralRealCartanChange s hs).val *
        RealMixedCartan.splitDiagonal (Matrix.diagonal d.val) *
          ((centralRealCartanChange s hs)⁻¹).val) *
        (centralRealCartanChange s hs).val =
      RealMixedCartan.splitDiagonal (Matrix.diagonal d.val) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc
      ((centralRealCartanChange s hs)⁻¹).val (centralRealCartanChange s hs).val,
      hC, Matrix.one_mul, Matrix.mul_one]
  rw [he]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    (by_cases hij : i = j <;>
      simp [RealMixedCartan.splitDiagonal, Matrix.fromBlocks, Matrix.diagonal_apply, hij])

private def centralSplitFrameChange : g ≃ₗ⁅ℂ⁆ g :=
  (centralCommonCoordinates s hs).trans (centralRealSplitCoordinates s hs).symm

private theorem centralSplitFrameChange_fixes_split :
    centralSplitFrameChange s hs (centralRegularComplexSplit s hs) =
      centralRegularComplexSplit s hs := by
  apply (centralRealSplitCoordinates s hs).injective
  change (centralRealSplitCoordinates s hs)
    ((centralRealSplitCoordinates s hs).symm
      (centralCommonCoordinates s hs (centralRegularComplexSplit s hs))) = _
  rw [LieEquiv.apply_symm_apply]
  apply Subtype.ext
  exact (centralCommonCoordinates_realSplit s hs (centralRegularSplitFunction s hs)).trans
    (centralRealSplitCoordinates_split s hs (centralRegularSplitFunction s hs)).symm

private theorem centralSplitFrameChange_mem_iff (X : g) :
    centralSplitFrameChange s hs X ∈ L ↔ X ∈ L := by
  change ⁅centralRegularComplexSplit s hs, centralSplitFrameChange s hs X⁆ = 0 ↔
    ⁅centralRegularComplexSplit s hs, X⁆ = 0
  have he : centralSplitFrameChange s hs ⁅centralRegularComplexSplit s hs, X⁆ =
      ⁅centralRegularComplexSplit s hs, centralSplitFrameChange s hs X⁆ := by
    rw [LieEquiv.map_lie, centralSplitFrameChange_fixes_split]
  constructor
  · intro h
    apply (centralSplitFrameChange s hs).injective
    change centralSplitFrameChange s hs ⁅centralRegularComplexSplit s hs, X⁆ =
      centralSplitFrameChange s hs 0
    rw [he, map_zero]
    exact h
  · intro h
    exact (he.symm.trans (congrArg (centralSplitFrameChange s hs) h)).trans
      (map_zero (centralSplitFrameChange s hs))

private theorem centralSplitFrameChange_maps_levi :
    (L).map (centralSplitFrameChange s hs).toLieHom = L := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact (centralSplitFrameChange_mem_iff s hs Y).mpr hY
    · intro hX
      refine ⟨(centralSplitFrameChange s hs).symm X, ?_,
        (centralSplitFrameChange s hs).apply_symm_apply X⟩
      apply (centralSplitFrameChange_mem_iff s hs _).mp
      rwa [LieEquiv.apply_symm_apply]

private def centralSplitFrameChangeOnLevi : L ≃ₗ⁅ℂ⁆ L :=
  (centralSplitFrameChange s hs).ofSubalgebras L L
    (centralSplitFrameChange_maps_levi s hs)

private theorem centralSplitFrameChangeOnLevi_apply (X : L) :
    (centralSplitFrameChangeOnLevi s hs X).val =
      centralSplitFrameChange s hs X.val :=
  LieEquiv.ofSubalgebras_apply _ _ _ (centralSplitFrameChange_maps_levi s hs) X

/-- The general linear Lie factors expressed in the same real frame
as the full compact orthogonal factor equivalence. -/
def centralRealOrdinaryLeviFiberLieEquiv :
    centralOrdinaryFiberLieAlgebras s hs ≃ₗ⁅ℂ⁆ L :=
  (centralOrdinaryLeviFiberLieEquiv s hs).trans (centralSplitFrameChangeOnLevi s hs)

theorem centralRealOrdinaryLeviFiberLieEquiv_coordinates
    (F : centralOrdinaryFiberLieAlgebras s hs) :
    centralRealSplitCoordinates s hs
      (centralRealOrdinaryLeviFiberLieEquiv s hs F).val =
        symplecticLevi (centralOrdinaryCompactFiberAssembly s hs F) := by
  simp only [centralRealOrdinaryLeviFiberLieEquiv, LieEquiv.trans_apply,
    centralSplitFrameChangeOnLevi_apply,
    centralSplitFrameChange, LieEquiv.apply_symm_apply]
  exact centralOrdinaryLeviFiberLieHom_coordinates s hs F

end ClassicalFPP.SectionFour

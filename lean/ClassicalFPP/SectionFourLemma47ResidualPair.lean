import AlgebraicFPP.Symplectic.ProjectedAction
import ClassicalFPP.SectionFourLemma47FibreMatrixAction
import ClassicalFPP.SectionFourLemma47ResidualCoordinate
import ClassicalFPP.RationalMatrixPairMap
import ClassicalFPP.ParabolicInflation

/-! The residual symplectic Harish-Chandra pair of the split Levi. -/

noncomputable section

open Matrix Module LieAlgebra TauCeti.Comodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n m : ℕ} {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)
  (f : Z ≃ Fin m)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp

local notation "w" => lemma47SplitAxis I e d
local notation "P" => lemma47SplitLeviPair w
local notation "Q" => (originalSymplecticCartanPair m).pairCoordinates
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "C₀" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m
local notation "L" => lemma47OriginalSplitLeviLie n w
local notation "O" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ
local notation "φ" => lemma47SplitResidualCoordinate I e d hd he f
local notation "α" => ((Equiv.sumCongr f f).symm.trans (lemma47ZeroSplitFibreEquiv I e d hd))
local notation "X" => lemma47SplitFibreDefiningModule w 0
local notation "Y" => originalSymplecticDefiningGKModule m
local notation "b" => (lemma47SplitFibreDefiningBasis w 0).reindex (α).symm
local notation "c" => Pi.basisFun ℂ (Fin m ⊕ Fin m)

private def reindexSymplecticLie :
    LieAlgebra.Symplectic.sp Z ℂ →ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp (Fin m) ℂ := by
  let F := symplecticCoordinateReindex (S := ℂ) f
  let t := F.toAlgHom.toLieHom.comp (LieAlgebra.Symplectic.sp Z ℂ).incl
  refine ⟨t.toLinearMap.codRestrict _ ?_, fun {x y} ↦ Subtype.ext (t.map_lie x y)⟩
  intro x
  have hx := x.property
  change x.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J Z ℂ) at hx
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hx
  change F x.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin m) ℂ)
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  have hh := congrArg F hx
  rw [map_mul, map_mul, map_neg, symplecticCoordinateReindex_J] at hh
  exact hh

/-- The residual Lie projection in the original real symplectic
complexification. -/
def lemma47SplitResidualOriginalLieProjection : L →ₗ⁅ℂ⁆ O :=
  (symplecticComplexification (I := Fin m)).symm.toLieHom.comp
    ((reindexSymplecticLie f).comp (lemma47SplitResidualLieProjection I e d hd))

local notation "p" => lemma47SplitResidualOriginalLieProjection I e d hd f

private theorem residual_target_action (x : O) :
    LinearMap.toMatrix (c) (c) ((Y).action x) = (symplecticComplexification x).val :=
  originalSymplecticDefiningGKModule_action m x

omit [Fintype J] [DecidableEq J] in
private theorem residual_action_matrices :
    (LinearMap.toMatrix (b) (b)).toLinearMap.comp (X).action.toLinearMap =
      ((LinearMap.toMatrix (c) (c)).toLinearMap.comp (Y).action.toLinearMap).comp (p).toLinearMap := by
  apply LinearMap.ext
  intro x
  change LinearMap.toMatrix (b) (b) ((X).action x) = LinearMap.toMatrix (c) (c) ((Y).action (p x))
  rw [lemma47SplitFibreDefiningBasis_action, residual_target_action]
  change (lemma47SplitFibreLieHom w 0 x).submatrix (α) (α) =
    (symplecticComplexification (I := Fin m)
      ((symplecticComplexification (I := Fin m)).symm
        (reindexSymplecticLie f (lemma47SplitResidualLieProjection I e d hd x)))).val
  rw [LieEquiv.apply_symm_apply]
  rfl

private theorem residual_coefficient_matrices :
    (letI : TauCeti.Comodule ℂ C₀ (Fin m ⊕ Fin m → ℂ) := (Y).coaction
     coefficientMatrix (C := C₀) (c)).map (φ) =
      (letI := (X).coaction; coefficientMatrix (C := B) (b)) := by
  have hc : (Y).coaction = compactSymplecticDefiningRepresentation m := by
    unfold originalSymplecticDefiningGKModule
    exact Representations.coaction_ofCoefficients _ _ _ _
  rw [hc]
  let _ := (X).coaction
  change (rationalDefiningCoefficientMatrix (compactSymplecticDefiningRepresentation m)).map (φ) = _
  rw [compactSymplecticDefiningRepresentation_coefficients, lemma47SplitResidualCoordinate_matrix]
  have hb : (b) = ((lemma47SplitFibreDefiningBasis w 0).reindex
      (lemma47ZeroSplitFibreEquiv I e d hd).symm).reindex (Equiv.sumCongr f f) := by
    ext i
    simp only [Basis.reindex_apply]
    rfl
  rw [hb, coefficientMatrix_reindex, lemma47SplitResidualCoefficients_basis]
  rfl

private theorem residual_target_faithful :
    Function.Injective ((LinearMap.toMatrix (c) (c)).toLinearMap.comp (Y).action.toLinearMap) := by
  intro x y h
  change LinearMap.toMatrix (c) (c) ((Y).action x) =
    LinearMap.toMatrix (c) (c) ((Y).action y) at h
  rw [residual_target_action, residual_target_action] at h
  exact symplecticComplexification.injective (Subtype.ext h)

theorem lemma47SplitResidualOriginalLieProjection_inclusion :
    (p).comp (P).inclusion = (coordinateRestrictedPair (Q) (φ)).inclusion :=
  Representations.pairMap_inclusion_of_actionMatrix (X) (Y) (b) (c) (φ) (p)
    (residual_coefficient_matrices I e d hd he f) (residual_action_matrices I e d hd f)
    (residual_target_faithful (m := m))

theorem lemma47SplitResidualOriginalLieProjection_adjoint :
    ((p).toLinearMap.rTensor B).comp (P).adjoint.coact =
      (coordinateRestrictedPair (Q) (φ)).adjoint.coact.comp (p).toLinearMap :=
  Representations.pairMap_adjoint_of_actionMatrix (X) (Y) (b) (c) (φ) (p)
    (residual_coefficient_matrices I e d hd he f) (residual_action_matrices I e d hd f)
    (residual_target_faithful (m := m))

/-- A module for the original residual symplectic pair, pulled back to
the actual split Levi. -/
def lemma47SplitResidualModule (H : Representations (Q)) : Representations (P) :=
  projectedModule (Q) (P) (φ) (p) (lemma47SplitResidualOriginalLieProjection_inclusion I e d hd he f)
    (lemma47SplitResidualOriginalLieProjection_adjoint I e d hd he f)
    H

end ClassicalFPP.SectionFour

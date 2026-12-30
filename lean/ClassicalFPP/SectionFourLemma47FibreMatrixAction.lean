import ClassicalFPP.SectionFourLemma47CompactCoefficients
import ClassicalFPP.RationalCovariantMatrix

/-! The compact adjoint and differential on the split eigenspaces. -/

noncomputable section

open Matrix Module TauCeti.Comodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (w : Fin n → ℝ)

local notation "L" => lemma47OriginalSplitLeviLie n w
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "P" => lemma47SplitLeviPair w

/-- In any reindexing of the standard basis of a split eigenspace,
the action matrix is the same reindexing of the Levi matrix block. -/
theorem lemma47SplitFibreDefiningBasis_action {I : Type} [Fintype I] [DecidableEq I]
    (a : ℝ) (f : I ≃ lemma47SplitFibre w a) (x : L) :
    let X := lemma47SplitFibreDefiningModule w a
    let b := (lemma47SplitFibreDefiningBasis w a).reindex f.symm
    LinearMap.toMatrix b b (X.action x) =
      (lemma47SplitFibreLieHom w a x).submatrix f f := by
  dsimp only
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply]
  change (lemma47SplitFibreDefiningEquiv w a
    ((lemma47SplitFibreDefiningModule w a).action x
      ((lemma47SplitFibreDefiningEquiv w a).symm
        (Pi.basisFun ℂ (lemma47SplitFibre w a) (f j))))) (f i) = _
  rw [lemma47SplitFibreDefiningEquiv_action, LinearEquiv.apply_symm_apply, Pi.basisFun_apply,
    Matrix.mulVec_single_one]
  rfl

/-- The compact tangent acts by the differentiated matrix of the
corresponding split block. -/
theorem lemma47SplitFibreDefiningBasis_tangent {I : Type} [Fintype I] [DecidableEq I]
    (a : ℝ) (f : I ≃ lemma47SplitFibre w a) (D : AlgebraicGroupLieAlgebra ℂ B) :
    letI := (lemma47SplitFibreDefiningModule w a).coaction
    let b := (lemma47SplitFibreDefiningBasis w a).reindex f.symm
    (lemma47SplitFibreLieHom w a ((P).inclusion D)).submatrix f f =
      (coefficientMatrix (C := B) b).map (tangentFunctional B D) := by
  dsimp only
  rw [← lemma47SplitFibreDefiningBasis_action w a f]
  exact Representations.tangent_actionMatrix (lemma47SplitFibreDefiningModule w a) _ D

end ClassicalFPP.SectionFour

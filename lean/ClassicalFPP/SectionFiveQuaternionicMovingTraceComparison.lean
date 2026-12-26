import ClassicalFPP.SectionFiveQuaternionicMovingBlockTrace
import ClassicalFPP.SectionFiveQuaternionicOrdinaryMatrixTrace
import ClassicalFPP.SectionFiveQuaternionicSplitTrace

/-! The moving-block trace is the original split trace differential on the entire ambient algebra. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 75000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

variable {s : ℕ} (m : ℕ) (I : Finset (Fin s))
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "K" => A ⊕ A
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _)
local notation "Q" => quaternionicOrdinaryCanonicalLieEquiv s m
local notation "Φ" => (E).trans (Q)
local notation "d" => quaternionicMovingLineParameters I
local notation "S" => quaternionicResidualSplitElement s m d

/-- The trace extension constructed on the moving-block Levi is half
the defining trace pairing with its original real split element. -/
theorem quaternionicMovingBlockTrace_eq_splitTrace :
    quaternionicMovingBlockTrace m I = quaternionicSplitTraceDirection s m d := by
  classical
  let r : A → ℂ := Sum.elim (fun _ ↦ 0)
    (Sum.elim (fun i ↦ if i ∈ I then 1 else 0) (fun i ↦ if i ∈ I then 1 else 0))
  have hP : quaternionicMovingBlockProjection m I =
      Matrix.diagonal (Sum.elim r (fun _ ↦ 0)) := by
    unfold quaternionicMovingBlockProjection
    congr 1
    funext u
    rcases u with (z | (i | i)) | (z | (i | i)) <;> rfl
  have hS : Matrix.diagonal (Sum.elim r (fun i ↦ -r i)) = ((Q) (S).val).val := by
    rw [quaternionicOrdinaryCanonicalLieEquiv_split]
    congr 1
    funext u
    rcases u with (z | (i | i)) | (z | (i | i)) <;>
      simp [r, quaternionicOrdinaryCanonicalSplitEigenvalues,
        quaternionicOrdinaryCanonicalSplitWeights, OrdinaryInduction.splitDiagonalWeights,
        quaternionicMovingLineParameters, apply_ite]
  apply LinearMap.ext
  intro X
  have hp : quaternionicMovingBlockTrace m I X =
      ∑ i : A, r i * ((Φ) X).val (.inl i) (.inl i) := by
    change Matrix.trace (quaternionicMovingBlockProjection m I * ((Φ) X).val) = _
    rw [hP]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero]
  calc
    _ = _ := hp
    _ = (1 / 2 : ℂ) * Matrix.trace (((Q) (S).val).val * ((Φ) X).val) := by
      exact (symplectic_positive_diagonal_sum_eq_half_trace r ((Φ) X)).trans
        (congrArg (fun T : Matrix K K ℂ ↦ (1 / 2 : ℂ) * Matrix.trace (T * ((Φ) X).val)) hS)
    _ = (1 / 2 : ℂ) * Matrix.trace ((S).val.val * ((E) X).val) :=
      congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z)
        (quaternionicOrdinaryCanonicalLieEquiv_trace_pair s m (S).val ((E) X))
    _ = _ := (quaternionicSplitTraceDirection_apply s m d X).symm

/-- The same actual moving functional is zero on the entire ambient
compact tangent, not only on the compact part of the fine Levi. -/
theorem quaternionicMovingBlockTrace_compact_zero
    (T : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)) :
    quaternionicMovingBlockTrace m I
      (quaternionicCompactOriginalTangentInclusion (s + m) s T) = 0 := by
  exact (LinearMap.congr_fun (quaternionicMovingBlockTrace_eq_splitTrace m I) _).trans
    (quaternionicSplitTraceDirection_compact_zero s m d T)

end ClassicalFPP.SectionFive

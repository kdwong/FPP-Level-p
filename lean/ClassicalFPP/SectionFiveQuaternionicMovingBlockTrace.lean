import ClassicalFPP.SectionFiveQuaternionicMovingBlockLevi
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLineAction
import Mathlib.LinearAlgebra.Matrix.Trace
import ClassicalFPP.CentralizerTraceCharacter

/-! The prescribed sum of line traces extends to a central character of the moving-block Levi. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {s : ℕ} (m : ℕ) (I : Finset (Fin s))
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "K" => A ⊕ A
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "Φ" => (quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _)).trans
  (quaternionicOrdinaryCanonicalLieEquiv s m)
local notation "d" => quaternionicResidualRegularParameters s
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "M" => quaternionicMovingBlockLevi m I

private def positiveMovingIndicator : K → ℂ
  | .inl (.inr (.inl i)) => if i ∈ I then 1 else 0
  | .inl (.inr (.inr i)) => if i ∈ I then 1 else 0
  | _ => 0

/-- Projection onto the positive defining axes of precisely the moving
quaternionic lines, in the prescribed common symplectic frame. -/
def quaternionicMovingBlockProjection : Matrix K K ℂ :=
  Matrix.diagonal (positiveMovingIndicator m I)

private theorem movingProjection_polynomial :
    let D := Matrix.diagonal (fun i ↦ (quaternionicOrdinaryCanonicalSplitEigenvalues s m
      (quaternionicMovingLineParameters I) i : ℂ))
    quaternionicMovingBlockProjection m I = (2 : ℂ)⁻¹ • (D * D + D) := by
  intro D
  dsimp only [D]
  rw [Matrix.diagonal_mul_diagonal']
  ext i j
  by_cases hij : i = j
  · subst j
    rcases i with (z | (i | i)) | (z | (i | i)) <;>
      simp only [quaternionicMovingBlockProjection, Matrix.diagonal_apply_eq,
        Matrix.smul_apply, Matrix.add_apply, positiveMovingIndicator,
        quaternionicOrdinaryCanonicalSplitEigenvalues,
        quaternionicOrdinaryCanonicalSplitWeights, OrdinaryInduction.splitDiagonalWeights,
        quaternionicMovingLineParameters, Sum.elim_inl, Sum.elim_inr,
        Complex.ofReal_neg, Complex.ofReal_zero, smul_eq_mul] <;>
      (try split_ifs) <;> norm_num
  · simp [quaternionicMovingBlockProjection, Matrix.diagonal_apply_ne _ hij]

private theorem movingProjection_trace (Y : Matrix K K ℂ) :
    Matrix.trace (quaternionicMovingBlockProjection m I * Y) =
      ∑ i ∈ I, (Y (.inl (.inr (.inl i))) (.inl (.inr (.inl i))) +
        Y (.inl (.inr (.inr i))) (.inl (.inr (.inr i)))) := by
  simp only [Matrix.trace, Matrix.diag_apply, quaternionicMovingBlockProjection,
    Matrix.diagonal_mul, Fintype.sum_sum_type, positiveMovingIndicator,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul, one_mul,
    ← Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  congr 1
  ext i
  simp

/-- The actual ambient linear extension of the sum of the moving line
traces. Its restriction to the larger Levi is a Lie algebra character. -/
def quaternionicMovingBlockTrace : Module.Dual ℂ g :=
  (Matrix.traceLinearMap K ℂ ℂ).comp
    ((LinearMap.mulLeft ℂ (quaternionicMovingBlockProjection m I)).comp
      (((LieAlgebra.Symplectic.sp A ℂ).incl.toLinearMap).comp (Φ).toLinearMap))

/-- On every element of the original fine Levi the extension is exactly
the prescribed sum of the actual defining quaternionic line traces. -/
theorem quaternionicMovingBlockTrace_original (X : L) :
    quaternionicMovingBlockTrace m I X.val =
      ∑ i ∈ I, quaternionicResidualRegularFibreTrace s m i X := by
  change Matrix.trace (quaternionicMovingBlockProjection m I * ((Φ) X.val).val) = _
  refine (movingProjection_trace m I _).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact (quaternionicResidualRegularFibreTrace_canonical s m i X).symm

private theorem movingProjection_commutes (X : M) :
    Commute (quaternionicMovingBlockProjection m I) ((Φ) X.val).val := by
  let D := Matrix.diagonal (fun i ↦ (quaternionicOrdinaryCanonicalSplitEigenvalues s m
    (quaternionicMovingLineParameters I) i : ℂ))
  let Y := ((Φ) X.val).val
  have hDY : D * Y = Y * D :=
    (quaternionicResidualOrdinaryLeviCanonicalEquiv_commutes s m
      (quaternionicMovingLineParameters I) X).eq.symm
  change quaternionicMovingBlockProjection m I * Y = Y * quaternionicMovingBlockProjection m I
  rw [movingProjection_polynomial]
  change ((2 : ℂ)⁻¹ • (D * D + D)) * Y = Y * ((2 : ℂ)⁻¹ • (D * D + D))
  rw [smul_mul_assoc, mul_smul_comm, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc D D Y, hDY, ← Matrix.mul_assoc D Y D, hDY, Matrix.mul_assoc Y D D]

private theorem trace_bracket_of_commute {J : Type*} [Fintype J] [DecidableEq J]
    (P U V : Matrix J J ℂ) (hPU : P * U = U * P) :
    Matrix.trace (P * (U * V - V * U)) = 0 := by
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
  calc
    Matrix.trace (P * (U * V)) = Matrix.trace ((U * P) * V) := by
      rw [← Matrix.mul_assoc, hPU]
    _ = Matrix.trace (P * (V * U)) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm U, Matrix.mul_assoc]

/-- The extended moving differential vanishes on brackets in the actual
larger Levi, by cyclic invariance of the defining trace. -/
theorem quaternionicMovingBlockTrace_bracket (X Y : M) :
    quaternionicMovingBlockTrace m I ⁅X.val, Y.val⁆ = 0 := by
  let U := ((Φ) X.val).val
  let V := ((Φ) Y.val).val
  let P := quaternionicMovingBlockProjection m I
  have hPU : P * U = U * P := (movingProjection_commutes m I X).eq
  change Matrix.trace (P * ((Φ) ⁅X.val, Y.val⁆).val) = 0
  have he : (Φ) ⁅X.val, Y.val⁆ = ⁅(Φ) X.val, (Φ) Y.val⁆ := (Φ).map_lie _ _
  exact (congrArg (fun Z : LieAlgebra.Symplectic.sp A ℂ ↦ Matrix.trace (P * Z.val)) he).trans
    (trace_bracket_of_commute P U V hPU)

attribute [local irreducible] quaternionicMovingBlockTrace
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

/-- The extension is central on the actual merged moving Levi. This is
the quaternionic form of the trace argument of Section 4. -/
theorem quaternionicMovingBlockTrace_zero_on_derived (Y : M)
    (hY : Y ∈ LieAlgebra.derivedSeries ℂ M 1) :
    quaternionicMovingBlockTrace m I Y.val = 0 := by
  let F : M →ₗ⁅ℂ⁆ Matrix K K ℂ :=
    (LieAlgebra.Symplectic.sp A ℂ).incl.comp ((Φ).toLieHom.comp (M).incl)
  let χ := centralizerTraceCharacter F (quaternionicMovingBlockProjection m I)
    (fun X ↦ (movingProjection_commutes m I X).eq)
  have hv (X : M) : χ X = quaternionicMovingBlockTrace m I X.val := by
    unfold quaternionicMovingBlockTrace
    rfl
  exact (hv Y).symm.trans (lieCharacter_zero_on_derived χ Y hY)

end ClassicalFPP.SectionFive

import ClassicalFPP.SectionFiveQuaternionicSplitElement
import ClassicalFPP.SectionFiveQuaternionicCompactInclusion
import ClassicalFPP.SymplecticMovingTrace

/-! The actual split trace differential annihilates the full original compact tangent. -/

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

attribute [local instance] LieRing.ofAssociativeRing

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "hε" => signaturePlaneSign_square (Fin (s + m)) (Fin s)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "O" => Fin (s + m) ⊕ Fin s
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "S" => quaternionicResidualSplitElement s m d
local notation "H" => (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ)

/-- Half the defining trace pairing with the actual real split element. -/
def quaternionicSplitTraceDirection : Module.Dual ℂ g :=
  (1 / 2 : ℂ) • (Matrix.traceLinearMap (O ⊕ O) ℂ ℂ).comp
    ((LinearMap.mulLeft ℂ (S).val.val).comp
      ((LieAlgebra.Symplectic.sp O ℂ).incl.toLinearMap.comp (E).toLinearMap))

theorem quaternionicSplitTraceDirection_apply (X : g) :
    quaternionicSplitTraceDirection s m d X =
      (1 / 2 : ℂ) * Matrix.trace ((S).val.val * ((E) X).val) := rfl

/-- Orthogonality of the split and compact directions is the defining
trace identity for the original Cartan involution. -/
theorem quaternionicSplitTraceDirection_compact_zero
    (T : AlgebraicGroupLieAlgebra ℂ B) :
    quaternionicSplitTraceDirection s m d
      (quaternionicCompactOriginalTangentInclusion (s + m) s T) = 0 := by
  let X := quaternionicCompactOriginalTangentInclusion (s + m) s T
  have hmem : X ∈ complexifiedLieSubalgebra
      (fixedLieSubalgebra (quaternionicSymplecticCartan ε hε)) := by
    rw [← quaternionicCompactOriginalTangentInclusion_range (s + m) s]
    exact ⟨T, rfl⟩
  have hθ := (SectionFour.complexified_fixed_iff (quaternionicSymplecticCartan ε hε)
    (quaternionicSymplecticCartan_involutive ε hε) X).mp hmem
  have hX : H * ((E) X).val * H = ((E) X).val :=
    (quaternionicSymplecticComplexification_theta ε hε X).symm.trans
      (congrArg (fun Z : g ↦ ((E) Z).val) hθ)
  have hS : H * (S).val.val * H = -(S).val.val := by
    have he := quaternionicSymplecticComplexification_theta ε hε ((1 : ℂ) ⊗ₜ[ℝ] S)
    have ht : complexificationLieEquiv (quaternionicSymplecticCartan ε hε)
        ((1 : ℂ) ⊗ₜ[ℝ] S) = -((1 : ℂ) ⊗ₜ[ℝ] S) := by
      rw [complexificationLieEquiv_tmul, quaternionicResidualSplitElement_theta,
        TensorProduct.tmul_neg]
    rw [ht, map_neg] at he
    have hs : ((E) ((1 : ℂ) ⊗ₜ[ℝ] S)).val = (S).val.val := by
      change (quaternionicSymplecticComplexificationMap ε ((1 : ℂ) ⊗ₜ[ℝ] S)).val = _
      rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
    change -((E) ((1 : ℂ) ⊗ₜ[ℝ] S)).val = H * ((E) ((1 : ℂ) ⊗ₜ[ℝ] S)).val * H at he
    rw [hs] at he
    exact he.symm
  have hz := matrix_trace_mul_eq_zero_of_involution H (S).val.val ((E) X).val
    (quaternionicSignatureForm_square ε hε) hS hX
  exact (quaternionicSplitTraceDirection_apply s m d X).trans
    ((congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) hz).trans (mul_zero _))

end ClassicalFPP.SectionFive

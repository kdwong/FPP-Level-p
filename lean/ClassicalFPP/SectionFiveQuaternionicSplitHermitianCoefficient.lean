import ClassicalFPP.SectionFiveQuaternionicSplitTensorCoefficient
import ClassicalFPP.FiniteCoordinateHermitian
import ClassicalFPP.CompactOrthogonality
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! The actual moving differential as the Hermitian coefficient of its original split tensor. -/

noncomputable section
open LieAlgebra ClassicalFPP.SectionSix
open scoped TensorProduct InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000

namespace ClassicalFPP.SectionFive

private local instance coordinateCore (r : ℕ) :
    InnerProductSpace.Core ℂ (Fin r ⊕ Fin r → ℂ) :=
  positiveHermitianCore (finiteCoordinateHermitianForm (Fin r ⊕ Fin r))
    (finiteCoordinateHermitianForm_symm _) (finiteCoordinateHermitianForm_positive _)
private local instance coordinateNormed (r : ℕ) :
    NormedAddCommGroup (Fin r ⊕ Fin r → ℂ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
private local instance coordinateSeminormed (r : ℕ) :
    SeminormedAddCommGroup (Fin r ⊕ Fin r → ℂ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
private local instance coordinateInner (r : ℕ) :
    InnerProductSpace ℂ (Fin r ⊕ Fin r → ℂ) :=
  InnerProductSpace.ofCore inferInstance

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)

private theorem coordinate_inner_single (r : ℕ) (i : Fin r ⊕ Fin r)
    (x : Fin r ⊕ Fin r → ℂ) : ⟪Pi.single i 1, x⟫_ℂ = x i := by
  change finiteCoordinateHermitianForm (Fin r ⊕ Fin r) (Pi.single i 1) x = x i
  simp [finiteCoordinateHermitianForm_apply, Pi.single_apply]

/-- In the fixed original coordinates, the split trace is exactly the
positive Hermitian coefficient of the same real split tensor. -/
theorem quaternionicSplitTraceDirection_tensor_inner (d : Fin s → ℝ)
    (t : (Fin (s + m) ⊕ Fin (s + m) → ℂ) ⊗[ℂ] (Fin s ⊕ Fin s → ℂ)) :
    quaternionicSplitTraceDirection s m d
      (originalQuaternionicNoncompactTensorEquiv (s + m) s t).val =
      ⟪quaternionicResidualSplitTensor s m d, t⟫_ℂ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Submodule.coe_add, ha, hb, inner_add_right]
  | tmul a b =>
    rw [quaternionicSplitTraceDirection_tensor_tmul]
    rw [quaternionicResidualSplitTensor, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [TensorProduct.inner_def, LinearMap.map_smulₛₗ₂,
      LinearMap.map_add₂, smul_eq_mul]
    change _ = (starRingEnd ℂ) (d i : ℂ) *
      (⟪Pi.single (.inl (i.castAdd m)) 1 ⊗ₜ[ℂ] Pi.single (.inr i) 1, a ⊗ₜ[ℂ] b⟫_ℂ +
        ⟪Pi.single (.inr (i.castAdd m)) 1 ⊗ₜ[ℂ] Pi.single (.inl i) 1, a ⊗ₜ[ℂ] b⟫_ℂ)
    simp only [TensorProduct.inner_tmul, coordinate_inner_single, Complex.conj_ofReal]

/-- The moving functional previously constructed on the actual Levi has
this same Hermitian coefficient on the original noncompact summand. -/
theorem quaternionicMovingBlockTrace_tensor_inner (I : Finset (Fin s))
    (t : (Fin (s + m) ⊕ Fin (s + m) → ℂ) ⊗[ℂ] (Fin s ⊕ Fin s → ℂ)) :
    quaternionicMovingBlockTrace m I
      (originalQuaternionicNoncompactTensorEquiv (s + m) s t).val =
      ⟪quaternionicResidualSplitTensor s m (quaternionicMovingLineParameters I), t⟫_ℂ := by
  rw [quaternionicMovingBlockTrace_eq_splitTrace]
  exact quaternionicSplitTraceDirection_tensor_inner s m _ t

end ClassicalFPP.SectionFive

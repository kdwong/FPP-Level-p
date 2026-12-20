import ClassicalFPP.SectionFiveExchangeMaps
import Mathlib.Algebra.Lie.Classical

/-! The actual symplectic modules and their exchange map in Proposition 5.3. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct BigOperators Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

section Symplectic

variable (I : Type*) [Fintype I] [DecidableEq I]

abbrev exchangeMatrix := Matrix (I ⊕ I) (I ⊕ I) ℂ
abbrev exchangeSymplecticLie := LieAlgebra.Symplectic.sp I ℂ

def exchangeSymplecticForm : LinearMap.BilinForm ℂ (I ⊕ I → ℂ) := Matrix.toBilin' (Matrix.J I ℂ)

theorem exchangeSymplecticForm_invariant (M : exchangeSymplecticLie I) (v w : I ⊕ I → ℂ) :
    exchangeSymplecticForm I (M.val *ᵥ v) w + exchangeSymplecticForm I v (M.val *ᵥ w) = 0 := by
  have hs : (Matrix.J I ℂ).IsSkewAdjoint M.val :=
    (mem_skewAdjointMatricesSubmodule (Matrix.J I ℂ) M.val).mp M.property
  change M.val.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-M.val) at hs
  rw [Matrix.mul_neg] at hs
  have ht : (M.val *ᵥ v) ⬝ᵥ (Matrix.J I ℂ *ᵥ w) =
      v ⬝ᵥ (M.val.transpose *ᵥ (Matrix.J I ℂ *ᵥ w)) :=
    (dotProduct_comm _ _).trans (Matrix.dotProduct_transpose_mulVec M.val v _).symm
  simp only [exchangeSymplecticForm, Matrix.toBilin'_apply']
  rw [ht, Matrix.mulVec_mulVec, hs, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_neg, neg_add_cancel]

/-- The symplectic contraction as a homomorphism of actual Lie modules. -/
def exchangeSymplecticContraction :
    MvPolynomial (I ⊕ I) ℂ ⊗[ℂ] (I ⊕ I → ℂ) →ₗ⁅ℂ, exchangeSymplecticLie I⁆ MvPolynomial (I ⊕ I) ℂ :=
  exchangeContractionLieHom (exchangeSymplecticForm I) (exchangeSymplecticLie I)
    (exchangeSymplecticForm_invariant I)

/-- The simultaneous kernel of multiplication and symplectic contraction. -/
def exchangeHook : LieSubmodule ℂ (exchangeSymplecticLie I)
    (MvPolynomial (I ⊕ I) ℂ ⊗[ℂ] (I ⊕ I → ℂ)) :=
  (exchangeSymmetrizationLieHom.restrictLie (exchangeSymplecticLie I)).ker ⊓
    (exchangeSymplecticContraction I).ker

/-- Symplectically self-adjoint trace-zero matrices, with the commutator action. -/
def exchangeNoncompact : LieSubmodule ℂ (exchangeSymplecticLie I) (exchangeMatrix I) where
  __ := selfAdjointMatricesSubmodule (Matrix.J I ℂ) ⊓ (Matrix.traceLinearMap (I ⊕ I) ℂ ℂ).ker
  lie_mem := by
    intro M D hD
    have hX : (Matrix.J I ℂ).IsSkewAdjoint M.val :=
      (mem_skewAdjointMatricesSubmodule (Matrix.J I ℂ) M.val).mp M.property
    have hD' := (mem_selfAdjointMatricesSubmodule (Matrix.J I ℂ) D).mp hD.1
    change M.val.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-M.val) at hX
    change D.transpose * Matrix.J I ℂ = Matrix.J I ℂ * D at hD'
    rw [Matrix.mul_neg] at hX
    constructor
    · apply (mem_selfAdjointMatricesSubmodule (Matrix.J I ℂ) _).mpr
      change (M.val * D - D * M.val).transpose * Matrix.J I ℂ =
        Matrix.J I ℂ * (M.val * D - D * M.val)
      calc
        _ = D.transpose * (M.val.transpose * Matrix.J I ℂ) -
            M.val.transpose * (D.transpose * Matrix.J I ℂ) := by
          simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_assoc]
        _ = D.transpose * (-(Matrix.J I ℂ * M.val)) - M.val.transpose * (Matrix.J I ℂ * D) := by rw [hX, hD']
        _ = -(D.transpose * Matrix.J I ℂ) * M.val - (M.val.transpose * Matrix.J I ℂ) * D := by noncomm_ring
        _ = Matrix.J I ℂ * (M.val * D - D * M.val) := by rw [hD', hX]; noncomm_ring
    · change (M.val * D - D * M.val).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

end Symplectic

/-- Apply the noncompact matrix to the defining tensor factor and multiply. -/
def exchangeModification {J : Type*} [Fintype J] [DecidableEq J] :
    Matrix J J ℂ →ₗ[ℂ] (MvPolynomial J ℂ ⊗[ℂ] (J → ℂ) →ₗ[ℂ] MvPolynomial J ℂ) where
  toFun D := exchangeSymmetrization.comp (TensorProduct.map LinearMap.id (Matrix.toLin' D))
  map_add' D E := by
    apply TensorProduct.ext
    ext p v
    simp [LinearMap.comp_apply, TensorProduct.map_tmul, mul_add]
  map_smul' c D := by
    apply TensorProduct.ext
    ext p v
    simp [LinearMap.comp_apply, TensorProduct.map_tmul]

@[simp] theorem exchangeModification_tmul {J : Type*} [Fintype J] [DecidableEq J]
    (D : Matrix J J ℂ) (p : MvPolynomial J ℂ) (v : J → ℂ) :
    exchangeModification D (p ⊗ₜ[ℂ] v) = p * SplitSymplecticEnd.linearPolynomial (D *ᵥ v) := rfl

/-- Equivariance of the exchange map, before restriction to the two symplectic submodules. -/
theorem exchangeModification_equivariant {J : Type*} [Fintype J] [DecidableEq J]
    (M D : Matrix J J ℂ) (t : MvPolynomial J ℂ ⊗[ℂ] (J → ℂ)) :
    ⁅M, exchangeModification D t⁆ = exchangeModification ⁅M, D⁆ t + exchangeModification D ⁅M, t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [lie_add, map_add, hx, hy]; abel
  | tmul p v =>
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, exchangeModification_tmul]
    change SplitSymplecticEnd.definingDerivation M (p * SplitSymplecticEnd.linearPolynomial (D *ᵥ v)) = _
    rw [Derivation.leibniz, SplitSymplecticEnd.definingDerivation_linear]
    simp only [Ring.lie_def, Matrix.sub_mulVec, Matrix.mulVec_mulVec, map_sub,
      smul_eq_mul, Matrix.lie_apply,
      show ⁅M, p⁆ = SplitSymplecticEnd.definingDerivation M p from rfl]
    ring

/-- Restriction of the exchange map to its two symplectic submodules. -/
def exchangeTransitionLinearMap (I : Type*) [Fintype I] [DecidableEq I] :
    exchangeNoncompact I ⊗[ℂ] exchangeHook I →ₗ[ℂ] MvPolynomial (I ⊕ I) ℂ :=
  TensorProduct.lift
    ((exchangeModification.comp (exchangeNoncompact I).toSubmodule.subtype).compl₂
      (exchangeHook I).toSubmodule.subtype)

/-- The exchange is a homomorphism of actual symplectic Lie modules. -/
def exchangeTransition (I : Type*) [Fintype I] [DecidableEq I] :
    exchangeNoncompact I ⊗[ℂ] exchangeHook I →ₗ⁅ℂ, exchangeSymplecticLie I⁆ MvPolynomial (I ⊕ I) ℂ where
  __ := exchangeTransitionLinearMap I
  map_lie' {M} {t} := by
    change exchangeTransitionLinearMap I ⁅M, t⁆ = ⁅M, exchangeTransitionLinearMap I t⁆
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [lie_add, map_add, hx, hy]
    | tmul D w =>
      rw [TensorProduct.LieModule.lie_tmul_right, map_add]
      change exchangeModification (⁅M, D⁆ : exchangeNoncompact I).val w.val +
        exchangeModification D.val (⁅M, w⁆ : exchangeHook I).val =
          ⁅M, exchangeModification D.val w.val⁆
      exact (exchangeModification_equivariant M.val D.val w.val).symm

end ClassicalFPP.SectionFive

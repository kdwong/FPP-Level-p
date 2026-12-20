import ClassicalFPP.SplitSymplecticEndParabolic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I ⊕ I → ℂ
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Pairing with the active isotropic line under the standard symplectic form. -/
def endPerpFunctional (i : I) : V →ₗ[ℂ] ℂ :=
  LinearMap.proj (.inr i) - LinearMap.proj (.inl i)

abbrev endPerp (i : I) : Submodule ℂ V := (endPerpFunctional i).ker

omit [Fintype I] [DecidableEq I] in
theorem endPerp_iff (i : I) (v : V) :
    v ∈ endPerp i ↔ v (.inr i) = v (.inl i) := by
  simp [endPerp, endPerpFunctional, sub_eq_zero]

def endLineInPerp (i : I) : endPerp i :=
  ⟨endLine i, (endPerp_iff i _).mpr (by simp [endLine])⟩

/-- The restriction of the split generator to the orthogonal hyperplane. -/
def endPerpProjection (i : I) : Module.End ℂ (endPerp i) :=
  ((LinearMap.proj (.inl i)).comp (endPerp i).subtype).smulRight (endLineInPerp i)

def endSplitGenerator (i : I) : M :=
  fromBlocks 0 (Matrix.single i i 1) (Matrix.single i i 1) 0

theorem endSplitGenerator_mem_symplectic (i : I) :
    endSplitGenerator i ∈ LieAlgebra.Symplectic.sp I ℂ := by
  change endSplitGenerator i ∈ skewAdjointMatricesSubmodule (J I ℂ)
  rw [mem_skewAdjointMatricesSubmodule]
  change (endSplitGenerator i).transpose * J I ℂ = J I ℂ * -(endSplitGenerator i)
  simp [endSplitGenerator, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_neg, Matrix.transpose_single]

theorem endSplitGenerator_perp (i : I) (v : endPerp i) :
    endSplitGenerator i *ᵥ v.val = (endPerpProjection i v).val := by
  have hv := (endPerp_iff i v.val).mp v.property
  change endSplitGenerator i *ᵥ v.val = v.val (.inl i) • endLine i
  simp only [endSplitGenerator, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add,
    add_zero, Matrix.single_mulVec_eq, one_mul]
  funext j
  cases j <;> simp [endLine, hv]

theorem endSplitGenerator_line (i : I) :
    endSplitGenerator i *ᵥ endLine i = endLine i := by
  simpa [endPerpProjection, endLineInPerp, endLine] using endSplitGenerator_perp i (endLineInPerp i)

theorem endSplitGenerator_mem_stabilizer (i : I) :
    endSplitGenerator i ∈ endLineStabilizer i :=
  ⟨endSplitGenerator_mem_symplectic i, 1, by simpa using endSplitGenerator_line i⟩

omit [Fintype I] in
theorem endPerpFunctional_surjective (i : I) : Function.Surjective (endPerpFunctional i) := by
  intro z
  refine ⟨Pi.single (.inr i) z, ?_⟩
  simp [endPerpFunctional]

theorem endPerp_finrank (i : I) :
    Module.finrank ℂ (endPerp i) + 1 = 2 * Fintype.card I := by
  have h := LinearMap.finrank_range_add_finrank_ker (endPerpFunctional i)
  rw [LinearMap.range_eq_top.mpr (endPerpFunctional_surjective i)] at h
  simpa! [endPerp, Module.finrank_pi, Fintype.card_sum, two_mul, add_comm] using h

theorem endPerpProjection_trace (i : I) :
    LinearMap.trace ℂ (endPerp i) (endPerpProjection i) = 1 := by
  rw [endPerpProjection, LinearMap.trace_smulRight]
  simp [endLineInPerp, endLine]

/-- The endomorphism $u\mapsto u+H_i u$ of the symplectic orthogonal hyperplane. -/
def endNilpotentParameterAction (i : I) : Module.End ℂ (endPerp i) :=
  LinearMap.id + endPerpProjection i

theorem endNilpotentParameterAction_trace (i : I) :
    LinearMap.trace ℂ (endPerp i) (endNilpotentParameterAction i) = 2 * (Fintype.card I : ℂ) := by
  rw [endNilpotentParameterAction, map_add, LinearMap.trace_id, endPerpProjection_trace]
  exact_mod_cast endPerp_finrank i

theorem half_endNilpotentParameterAction_trace (i : I) :
    (1 / 2 : ℂ) * LinearMap.trace ℂ (endPerp i) (endNilpotentParameterAction i) =
      Fintype.card I := by
  rw [endNilpotentParameterAction_trace]
  ring

/-- The symplectic rank-two endomorphism $u\mapsto(u\ell^t+\ell u^t)J$. -/
def endNilpotentLinear (i : I) : V →ₗ[ℂ] M where
  toFun u := (vecMulVec u (endLine i) + vecMulVec (endLine i) u) * J I ℂ
  map_add' u v := by
    simp only [add_vecMulVec, vecMulVec_add, Matrix.add_mul]
    abel
  map_smul' c u := by
    simp only [smul_vecMulVec, vecMulVec_smul, ← smul_add, smul_mul_assoc, RingHom.id_apply]

theorem endNilpotentLinear_mem_symplectic (i : I) (u : V) :
    endNilpotentLinear i u ∈ LieAlgebra.Symplectic.sp I ℂ := by
  change endNilpotentLinear i u ∈ skewAdjointMatricesSubmodule (J I ℂ)
  rw [mem_skewAdjointMatricesSubmodule]
  change ((vecMulVec u (endLine i) + vecMulVec (endLine i) u) * J I ℂ).transpose * J I ℂ =
    J I ℂ * -((vecMulVec u (endLine i) + vecMulVec (endLine i) u) * J I ℂ)
  simp only [Matrix.transpose_mul, Matrix.transpose_add, transpose_vecMulVec, J_transpose]
  noncomm_ring

theorem endNilpotentLinear_injective (i : I) : Function.Injective (endNilpotentLinear i) := by
  intro u v h
  have hJ : J I ℂ * -J I ℂ = 1 := by rw [Matrix.mul_neg, J_squared, neg_neg]
  have hs := congrArg (fun a : M => a * -J I ℂ) h
  change ((vecMulVec u (endLine i) + vecMulVec (endLine i) u) * J I ℂ) * -J I ℂ =
    ((vecMulVec v (endLine i) + vecMulVec (endLine i) v) * J I ℂ) * -J I ℂ at hs
  simp only [Matrix.mul_assoc, hJ, Matrix.mul_one] at hs
  have hd := congrArg (fun a : M => a (.inl i) (.inl i)) hs
  simp only [Matrix.add_apply, vecMulVec_apply, endLine, Sum.elim_inl, Pi.single_eq_same,
    mul_one, one_mul] at hd
  have hc : u (.inl i) = v (.inl i) := by linear_combination (1 / 2 : ℂ) * hd
  funext j
  have hj := congrArg (fun a : M => a j (.inl i)) hs
  simp only [Matrix.add_apply, vecMulVec_apply, endLine, Sum.elim_inl, Pi.single_eq_same, mul_one] at hj
  rw [hc] at hj
  exact add_right_cancel hj

/-- The adjoint action on the rank-two endomorphisms is the defining action
on the parameter plus the infinitesimal character of the active line. -/
theorem endNilpotentLinear_commutator (i : I) (a : M)
    (ha : a ∈ LieAlgebra.Symplectic.sp I ℂ) (x : ℂ)
    (hx : a *ᵥ endLine i = x • endLine i) (u : V) :
    ⁅a, endNilpotentLinear i u⁆ = endNilpotentLinear i (a *ᵥ u) + x • endNilpotentLinear i u := by
  change a ∈ skewAdjointMatricesSubmodule (J I ℂ) at ha
  rw [mem_skewAdjointMatricesSubmodule] at ha
  change a.transpose * J I ℂ = J I ℂ * -a at ha
  have hA : a.transpose * J I ℂ = -(J I ℂ * a) := by
    simpa only [Matrix.mul_neg] using ha
  have hprod (b : M) : a * (b * J I ℂ) - (b * J I ℂ) * a =
      (a * b + b * a.transpose) * J I ℂ := by
    rw [Matrix.add_mul, Matrix.mul_assoc a b, Matrix.mul_assoc b a.transpose, hA]
    noncomm_ring
  let S := vecMulVec u (endLine i) + vecMulVec (endLine i) u
  change a * (S * J I ℂ) - (S * J I ℂ) * a = _
  calc
    _ = (a * S + S * a.transpose) * J I ℂ := hprod S
    _ = _ := by
      have hS : a * S + S * a.transpose =
          (vecMulVec (a *ᵥ u) (endLine i) + vecMulVec (endLine i) (a *ᵥ u)) + x • S := by
        simp only [S, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul,
          vecMul_transpose, hx, smul_vecMulVec, vecMulVec_smul]
        module
      rw [hS, Matrix.add_mul, smul_mul_assoc]
      rfl

theorem endNilpotentLinear_mulVec (i : I) (u v : V) :
    endNilpotentLinear i u *ᵥ v =
      dotProduct (endLine i) (J I ℂ *ᵥ v) • u + dotProduct u (J I ℂ *ᵥ v) • endLine i := by
  change ((vecMulVec u (endLine i) + vecMulVec (endLine i) u) * J I ℂ) *ᵥ v = _
  rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, op_smul_eq_smul]

theorem endLine_symplectic_pair (i : I) (v : V) :
    dotProduct v (J I ℂ *ᵥ endLine i) = v (.inr i) - v (.inl i) := by
  simp [J, endLine, Matrix.fromBlocks_mulVec, dotProduct, Matrix.one_apply,
    mul_ite, sub_eq_add_neg, add_comm]

theorem symplectic_self_pair (v : V) : dotProduct v (J I ℂ *ᵥ v) = 0 := by
  simp [J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, dotProduct, mul_comm]

theorem endNilpotentLinear_kills_line (i : I) (u : endPerp i) :
    endNilpotentLinear i u.val *ᵥ endLine i = 0 := by
  have he : dotProduct (endLine i) (J I ℂ *ᵥ endLine i) = 0 := by
    rw [endLine_symplectic_pair]
    simp [endLine]
  have hu : dotProduct u.val (J I ℂ *ᵥ endLine i) = 0 := by
    rw [endLine_symplectic_pair, (endPerp_iff i u.val).mp u.property, sub_self]
  change ((vecMulVec u.val (endLine i) + vecMulVec (endLine i) u.val) * J I ℂ) *ᵥ endLine i = 0
  simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec,
    vecMulVec_mulVec, he, hu, MulOpposite.op_zero, zero_smul, add_zero]

/-- Every matrix in the parametrized nilpotent subspace has square zero. -/
theorem endNilpotentLinear_square_zero (i : I) (u : endPerp i) :
    endNilpotentLinear i u.val * endNilpotentLinear i u.val = 0 := by
  have he : dotProduct (endLine i) (J I ℂ *ᵥ u.val) = 0 := by
    have h := Matrix.dotProduct_transpose_mulVec (J I ℂ) u.val (endLine i)
    rw [J_transpose, Matrix.neg_mulVec, dotProduct_neg, endLine_symplectic_pair,
      (endPerp_iff i u.val).mp u.property, sub_self, neg_zero] at h
    exact h.symm
  have hu : endNilpotentLinear i u.val *ᵥ u.val = 0 := by
    rw [endNilpotentLinear_mulVec, he, symplectic_self_pair]
    simp
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simp only [Matrix.toLin'_apply, Matrix.zero_mulVec]
  rw [← Matrix.mulVec_mulVec, endNilpotentLinear_mulVec i u.val v, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hu, endNilpotentLinear_kills_line]
  simp

def endNilpotentEmbedding (i : I) : endPerp i →ₗ[ℂ] M :=
  (endNilpotentLinear i).comp (endPerp i).subtype

abbrev endNilpotentSpace (i : I) : Submodule ℂ M := (endNilpotentEmbedding i).range

def endNilpotentEquiv (i : I) : endPerp i ≃ₗ[ℂ] endNilpotentSpace i :=
  LinearEquiv.ofInjective _ ((endNilpotentLinear_injective i).comp Subtype.val_injective)

theorem endNilpotentEmbedding_mem_stabilizer (i : I) (u : endPerp i) :
    endNilpotentEmbedding i u ∈ endLineStabilizer i := by
  refine ⟨endNilpotentLinear_mem_symplectic i u.val, 0, ?_⟩
  change endNilpotentLinear i u.val *ᵥ endLine i = 0 • endLine i
  simpa using endNilpotentLinear_kills_line i u

def endNilpotentAdjoint (i : I) : Module.End ℂ (endNilpotentSpace i) :=
  (endNilpotentEquiv i).conj (endNilpotentParameterAction i)

/-- The transported endomorphism is precisely the actual matrix commutator. -/
theorem endNilpotentAdjoint_apply (i : I) (u : endNilpotentSpace i) :
    (endNilpotentAdjoint i u).val = ⁅endSplitGenerator i, u.val⁆ := by
  obtain ⟨v, rfl⟩ := (endNilpotentEquiv i).surjective u
  simp only [endNilpotentAdjoint, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  change endNilpotentLinear i ((endNilpotentParameterAction i v).val) =
    ⁅endSplitGenerator i, endNilpotentLinear i v.val⁆
  rw [endNilpotentLinear_commutator i _ (endSplitGenerator_mem_symplectic i) 1
    (by simpa using endSplitGenerator_line i), endSplitGenerator_perp]
  simp [endNilpotentParameterAction, map_add, add_comm]

theorem endNilpotentAdjoint_trace (i : I) :
    LinearMap.trace ℂ (endNilpotentSpace i) (endNilpotentAdjoint i) = 2 * (Fintype.card I : ℂ) := by
  rw [endNilpotentAdjoint, LinearMap.trace_conj', endNilpotentParameterAction_trace]

theorem half_endNilpotentAdjoint_trace (i : I) :
    (1 / 2 : ℂ) * LinearMap.trace ℂ (endNilpotentSpace i) (endNilpotentAdjoint i) =
      Fintype.card I := by
  rw [endNilpotentAdjoint_trace]
  ring

end ClassicalFPP.SplitSymplecticEnd

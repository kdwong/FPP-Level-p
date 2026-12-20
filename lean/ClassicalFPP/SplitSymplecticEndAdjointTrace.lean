import ClassicalFPP.SplitSymplecticEndLeviAction
import Mathlib.LinearAlgebra.PID

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I ⊕ I → ℂ
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "sp" => LieAlgebra.Symplectic.sp I ℂ

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem symplectic_equation (a : M) (ha : a ∈ sp) :
    a.transpose * J I ℂ = J I ℂ * -a := by
  change a ∈ skewAdjointMatricesSubmodule (J I ℂ) at ha
  rw [mem_skewAdjointMatricesSubmodule] at ha
  exact ha

theorem symplectic_trace_eq_zero (a : M) (ha : a ∈ sp) : a.trace = 0 := by
  have hd (j : I) : a (.inr j) (.inr j) = -a (.inl j) (.inl j) := by
    have h := congrArg (fun b : M => b (.inl j) (.inr j)) (symplectic_equation a ha)
    simpa [J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h.symm
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  simp [hd]

variable (i : I)

theorem endPerpFunctional_action (a : endLineStabilizer i) (v : V) :
    endPerpFunctional i (a.val *ᵥ v) = -endLineCharacter i a * endPerpFunctional i v := by
  have ht : a.val.transpose *ᵥ (J I ℂ *ᵥ endLine i) =
      -(endLineCharacter i a • (J I ℂ *ᵥ endLine i)) := by
    have h := congrArg (fun b : M => b *ᵥ endLine i) (symplectic_equation a.val a.property.1)
    simpa only [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, endLineCharacter_action,
      Matrix.mulVec_neg, Matrix.mulVec_smul] using h
  change (a.val *ᵥ v) (.inr i) - (a.val *ᵥ v) (.inl i) =
    -endLineCharacter i a * (v (.inr i) - v (.inl i))
  rw [← endLine_symplectic_pair, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
    ht, dotProduct_neg, dotProduct_smul, endLine_symplectic_pair]
  simp [smul_eq_mul]

def endPerpAction (a : endLineStabilizer i) : Module.End ℂ (endPerp i) :=
  (Matrix.toLin' a.val).restrict (fun v hv => endPerp_stable i a v hv)

theorem endPerpAction_trace (a : endLineStabilizer i) :
    LinearMap.trace ℂ (endPerp i) (endPerpAction i a) = endLineCharacter i a := by
  let q := (endPerpFunctional i).smulRight (Pi.single (.inr i) 1 : V)
  have hq : LinearMap.trace ℂ V q = 1 := by
    rw [LinearMap.trace_smulRight]
    simp [endPerpFunctional]
  let g := Matrix.toLin' a.val + endLineCharacter i a • q
  have hf (v : V) : g v ∈ endPerp i := by
    change endPerpFunctional i (g v) = 0
    simp only [g, q, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      Matrix.toLin'_apply, map_add, map_smul, endPerpFunctional_action]
    simp [endPerpFunctional, smul_eq_mul]
  have hr : g.restrict (fun v _ => hf v) = endPerpAction i a := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have hv : endPerpFunctional i v.val = 0 := v.property
    change (Matrix.toLin' a.val) v.val + endLineCharacter i a • q v.val =
      (Matrix.toLin' a.val) v.val
    simp [q, hv]
  have ht := LinearMap.trace_restrict_eq_of_forall_mem (endPerp i) g hf
  rw [hr] at ht
  simpa only [g, map_add, map_smul, Matrix.trace_toLin'_eq,
    symplectic_trace_eq_zero a.val a.property.1, hq, smul_eq_mul, mul_one, zero_add] using ht

/-- The defining action on the hyperplane, tensored with the character of the active line. -/
def endParabolicParameterAction (a : endLineStabilizer i) : Module.End ℂ (endPerp i) :=
  endPerpAction i a + endLineCharacter i a • LinearMap.id

theorem endParabolicParameterAction_apply (a : endLineStabilizer i) (v : endPerp i) :
    (endParabolicParameterAction i a v).val =
      a.val *ᵥ v.val + endLineCharacter i a • v.val := by
  change (Matrix.toLin' a.val) v.val + endLineCharacter i a • v.val = _
  rw [Matrix.toLin'_apply]

theorem endParabolicParameterAction_trace (a : endLineStabilizer i) :
    LinearMap.trace ℂ (endPerp i) (endParabolicParameterAction i a) =
      2 * (Fintype.card I : ℂ) * endLineCharacter i a := by
  rw [endParabolicParameterAction, map_add, map_smul, LinearMap.trace_id, endPerpAction_trace]
  simp only [smul_eq_mul]
  have hd : (Module.finrank ℂ (endPerp i) : ℂ) + 1 = 2 * (Fintype.card I : ℂ) := by
    exact_mod_cast endPerp_finrank i
  linear_combination endLineCharacter i a * hd

def endParabolicAdjoint (a : endLineStabilizer i) : Module.End ℂ (endNilpotentSpace i) :=
  (endNilpotentEquiv i).conj (endParabolicParameterAction i a)

theorem endParabolicAdjoint_apply (a : endLineStabilizer i) (u : endNilpotentSpace i) :
    (endParabolicAdjoint i a u).val = ⁅a.val, u.val⁆ := by
  obtain ⟨v, rfl⟩ := (endNilpotentEquiv i).surjective u
  simp only [endParabolicAdjoint, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  change endNilpotentLinear i ((endParabolicParameterAction i a v).val) =
    ⁅a.val, endNilpotentLinear i v.val⁆
  rw [endParabolicParameterAction_apply, map_add, map_smul,
    endNilpotentLinear_commutator i a.val a.property.1 _ (endLineCharacter_action i a)]

def endParabolicAdjointHom : endLineStabilizer i →ₗ⁅ℂ⁆ Module.End ℂ (endNilpotentSpace i) where
  toFun := endParabolicAdjoint i
  map_add' a b := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change (endParabolicAdjoint i (a + b) u).val =
      (endParabolicAdjoint i a u).val + (endParabolicAdjoint i b u).val
    simp only [endParabolicAdjoint_apply]
    exact add_lie a.val b.val u.val
  map_smul' c a := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change (endParabolicAdjoint i (c • a) u).val = c • (endParabolicAdjoint i a u).val
    simp only [endParabolicAdjoint_apply]
    exact smul_lie c a.val u.val
  map_lie' := by
    intro a b
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change (endParabolicAdjoint i ⁅a, b⁆ u).val =
      (endParabolicAdjoint i a (endParabolicAdjoint i b u)).val -
        (endParabolicAdjoint i b (endParabolicAdjoint i a u)).val
    simp only [endParabolicAdjoint_apply]
    exact lie_lie a.val b.val u.val

theorem endParabolicAdjoint_trace (a : endLineStabilizer i) :
    LinearMap.trace ℂ (endNilpotentSpace i) (endParabolicAdjoint i a) =
      2 * (Fintype.card I : ℂ) * endLineCharacter i a := by
  rw [endParabolicAdjoint, LinearMap.trace_conj', endParabolicParameterAction_trace]

theorem half_endParabolicAdjoint_trace (a : endLineStabilizer i) :
    (1 / 2 : ℂ) * LinearMap.trace ℂ (endNilpotentSpace i) (endParabolicAdjoint i a) =
      (Fintype.card I : ℂ) * endLineCharacter i a := by
  rw [endParabolicAdjoint_trace]
  ring

theorem half_endParabolicPartAdjoint_trace (s : Matrix I I ℂ) (hs : s.IsSymm) :
    (1 / 2 : ℂ) * LinearMap.trace ℂ (endNilpotentSpace i)
      (endParabolicAdjoint i ⟨endParabolicPart i s, endParabolicPart_mem_stabilizer i s hs⟩) =
      (Fintype.card I : ℂ) * s i i := by
  rw [half_endParabolicAdjoint_trace, endParabolicPart_character i s hs]

end ClassicalFPP.SplitSymplecticEnd

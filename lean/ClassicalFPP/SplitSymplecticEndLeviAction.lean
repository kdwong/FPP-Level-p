import ClassicalFPP.SplitSymplecticEndLeviKernel
import Mathlib.Algebra.Lie.Prod
import Mathlib.Data.Fintype.BigOperators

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

variable (i : I)

local notation "R" => {j : I // j ≠ i} ⊕ {j : I // j ≠ i}
local notation "spR" => LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ

def endResidualLinear : M →ₗ[ℂ] Matrix R R ℂ where
  toFun a := a.submatrix (residualIndex i) (residualIndex i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem endResidual_mem_symplectic (a : M) (ha : a ∈ sp) : endResidualLinear i a ∈ spR := by
  change endResidualLinear i a ∈ skewAdjointMatricesSubmodule (J {j : I // j ≠ i} ℂ)
  rw [mem_skewAdjointMatricesSubmodule]
  change (endResidualLinear i a).transpose * J {j : I // j ≠ i} ℂ =
    J {j : I // j ≠ i} ℂ * -(endResidualLinear i a)
  apply Matrix.ext
  intro p q
  have h := congrArg (fun b : M => b (residualIndex i p) (residualIndex i q)) (symplectic_equation a ha)
  rcases p with p | p <;> rcases q with q | q <;>
    simpa [endResidualLinear, residualIndex, J, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, Matrix.one_apply] using h

theorem endLineCharacter_action (a : endLineStabilizer i) :
    a.val *ᵥ endLine i = endLineCharacter i a • endLine i := by
  obtain ⟨x, hx⟩ := a.property.2
  rw [endLineCharacter_eq i a x hx]
  exact hx

theorem endPerp_stable (a : endLineStabilizer i) (v : V) (hv : v ∈ endPerp i) :
    a.val *ᵥ v ∈ endPerp i := by
  have ht : a.val.transpose *ᵥ (J I ℂ *ᵥ endLine i) =
      -(endLineCharacter i a • (J I ℂ *ᵥ endLine i)) := by
    have h := congrArg (fun b : M => b *ᵥ endLine i) (symplectic_equation a.val a.property.1)
    simpa only [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, endLineCharacter_action,
      Matrix.mulVec_neg, Matrix.mulVec_smul] using h
  have hp : dotProduct v (J I ℂ *ᵥ endLine i) = 0 := by
    rw [endLine_symplectic_pair, (endPerp_iff i v).mp hv, sub_self]
  have hz : dotProduct (a.val *ᵥ v) (J I ℂ *ᵥ endLine i) = 0 := by
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, ht, dotProduct_neg,
      dotProduct_smul, hp, smul_zero, neg_zero]
  rw [endLine_symplectic_pair] at hz
  exact (endPerp_iff i _).mpr (sub_eq_zero.mp hz)

private theorem endLine_off_columns (a : endLineStabilizer i) (p : R) :
    a.val (residualIndex i p) (.inl i) + a.val (residualIndex i p) (.inr i) = 0 := by
  have h := congrFun (endLineCharacter_action i a) (residualIndex i p)
  rcases p with p | p <;>
    simpa [endLine, Matrix.mulVec, dotProduct, residualIndex, Pi.single_apply,
      mul_ite, p.property] using h

private theorem endLine_off_rows (a : endLineStabilizer i) (q : R) :
    a.val (.inl i) (residualIndex i q) = a.val (.inr i) (residualIndex i q) := by
  have hv : (Pi.single (residualIndex i q) 1 : V) ∈ endPerp i := by
    rw [endPerp_iff]
    rcases q with q | q <;> simp [residualIndex, Ne.symm q.property]
  have h := (endPerp_iff i _).mp (endPerp_stable i a _ hv)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using h.symm

/-- The complementary block is the actual action on the symplectic quotient
of the invariant hyperplane by its active line. -/
theorem endResidual_mul (a b : endLineStabilizer i) :
    endResidualLinear i (a.val * b.val) = endResidualLinear i a.val * endResidualLinear i b.val := by
  apply Matrix.ext
  intro p q
  change (a.val * b.val) (residualIndex i p) (residualIndex i q) =
    (a.val.submatrix (residualIndex i) (residualIndex i) *
      b.val.submatrix (residualIndex i) (residualIndex i)) p q
  have hp (j : {j : I // j ≠ i}) : residualIndex i (.inl j) = .inl j.val := rfl
  have hm (j : {j : I // j ≠ i}) : residualIndex i (.inr j) = .inr j.val := rfl
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_sum_type,
    hp, hm]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, Fintype.sum_eq_add_sum_subtype_ne _ i,
    endLine_off_rows i b q]
  linear_combination b.val (.inr i) (residualIndex i q) * endLine_off_columns i a p

def endResidualLieHom : endLineStabilizer i →ₗ⁅ℂ⁆ spR where
  toFun a := ⟨endResidualLinear i a.val, endResidual_mem_symplectic i a.val a.property.1⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  map_lie' := by
    intro a b
    apply Subtype.ext
    change endResidualLinear i (a.val * b.val - b.val * a.val) =
      endResidualLinear i a.val * endResidualLinear i b.val -
        endResidualLinear i b.val * endResidualLinear i a.val
    rw [map_sub, endResidual_mul, endResidual_mul]

def endLeviLieHom : endLineStabilizer i →ₗ⁅ℂ⁆ ℂ × spR :=
  (endLineCharacter i).prod (endResidualLieHom i)

theorem endLeviLieHom_zero_iff (a : endLineStabilizer i) :
    endLeviLieHom i a = 0 ↔ a.val ∈ endNilpotentSpace i := by
  change (endLineCharacter i a, endResidualLieHom i a) = (0, 0) ↔ _
  constructor
  · intro h
    have hc : endLineCharacter i a = 0 := congrArg Prod.fst h
    have hr : a.val.submatrix (residualIndex i) (residualIndex i) = 0 :=
      congrArg (fun b : ℂ × spR => b.2.val) h
    exact (endNilpotentSpace_iff i a.val).mpr ⟨a.property.1,
      by rw [endLineCharacter_action i a, hc, zero_smul], hr⟩
  · intro h
    obtain ⟨_, hl, hr⟩ := (endNilpotentSpace_iff i a.val).mp h
    apply Prod.ext
    · simpa [endLineCharacter] using congrFun hl (.inl i)
    · exact Subtype.ext hr

def endNilpotentIdeal : LieIdeal ℂ (endLineStabilizer i) := (endLeviLieHom i).ker

theorem endNilpotentIdeal_image :
    (endNilpotentIdeal i).toSubmodule.map (endLineStabilizer i).incl.toLinearMap = endNilpotentSpace i := by
  apply Submodule.ext
  intro a
  constructor
  · rintro ⟨b, hb, rfl⟩
    change endLeviLieHom i b = 0 at hb
    exact (endLeviLieHom_zero_iff i b).mp hb
  · intro ha
    obtain ⟨hs, hl, _⟩ := (endNilpotentSpace_iff i a).mp ha
    have hp : a ∈ endLineStabilizer i := ⟨hs, 0, by simpa using hl⟩
    refine ⟨⟨a, hp⟩, ?_, rfl⟩
    change endLeviLieHom i ⟨a, hp⟩ = 0
    exact (endLeviLieHom_zero_iff i _).mpr ha

end ClassicalFPP.SplitSymplecticEnd

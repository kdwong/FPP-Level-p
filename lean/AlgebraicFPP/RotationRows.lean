import ClassicalFPP.SectionSixSignatureMatrices
import AlgebraicFPP.PlaneReflection
import AlgebraicFPP.FrameIdeal

/-! The nonzero entries of a compact rotation supported on the
larger zero summand. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrthogonalReflection
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

local notation "𝔤₀" => SignatureRealLieAlgebra E I F K
local notation "𝔤" => ℂ ⊗[ℝ] (𝔤₀)
local notation "N" => OrthogonalCompactIndex E I F K
local notation "u" => firstAxis E I F K
local notation "v" => secondAxis E I F K
local notation "D₀" => realOrthogonalSignatureMatrix E I F K
local notation "T₀" => signatureRotationMatrix E I F K

/-- The sign of the real form on a definite coordinate plane. -/
def planeSign {I K : Type} : I ⊕ K → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

theorem signature_row (p : I ⊕ K) (n : N) :
    (D₀) ((v) p) n = if (v) p = n then planeSign p else 0 := by
  rcases p with p|p <;> rcases n with n|n <;>
    simp [secondAxis,realOrthogonalSignatureMatrix,fromBlocks,Matrix.one_apply,planeSign] <;>
    split <;> simp_all

variable (a : I → ℝ) (b : K → ℝ)

theorem rotation_row (p : I ⊕ K) (n : N) :
    (T₀) a b ((u) p) n = if (v) p = n then -Sum.elim a b p else 0 := by
  rcases p with p|p <;> rcases n with (j|j|j)|(j|j|j) <;>
    simp [firstAxis,secondAxis,signatureRotationMatrix,compactRowRotation,
      compactPairRotation,Matrix.fromBlocks,Matrix.diagonal_apply]

theorem rotation_entry (p : I ⊕ K) :
    (T₀) a b ((v) p) ((u) p) = Sum.elim a b p := by
  cases p <;> simp [firstAxis,secondAxis,signatureRotationMatrix,compactRowRotation,
    compactPairRotation,Matrix.fromBlocks,Matrix.diagonal_apply]

variable {J M : Type} [Fintype J] [DecidableEq J] [Fintype M] [DecidableEq M]
  (A : Frame (OrthogonalCompactIndex E I F K) J M) (s : ℝ)
  (hD : A.form = s • (realOrthogonalSignatureMatrix E I F K)) (hT : A.grading = (signatureRotationMatrix E I F K) a b)

include hD hT in
theorem supported_entry (X : Matrix (N) (N) ℂ) (hx : A.Supported X) (p : I ⊕ K)
    (hp : X ((v) p) ((u) p) ≠ 0) : s * planeSign p = 1 ∧ Sum.elim a b p = 0 := by
  have he := congrArg (fun Y : Matrix (N) (N) ℂ ↦ Y ((v) p) ((u) p)) hx.1
  have ht := congrArg (fun Y : Matrix (N) (N) ℂ ↦ Y ((u) p) ((u) p)) hx.2
  rw [hD,Matrix.mul_apply,Finset.sum_eq_single ((v) p)] at he
  · simp only [Matrix.map_apply, Matrix.smul_apply,smul_eq_mul,signature_row,
      if_pos] at he
    have he' : ((s * planeSign p : ℝ) : ℂ) = 1 := mul_right_cancel₀ hp
      (he.trans (one_mul _).symm)
    refine ⟨by exact_mod_cast he',?_⟩
    rw [hT,Matrix.mul_apply,Finset.sum_eq_single ((v) p)] at ht
    · simp only [Matrix.map_apply, rotation_row, if_pos,
        Matrix.zero_apply] at ht
      exact neg_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hp))
    · intro n _ hn
      simp [rotation_row,Ne.symm hn]
    · simp
  · intro n _ hn
    simp [signature_row,Ne.symm hn]
  · simp

end ClassicalFPP.OrthogonalReflection

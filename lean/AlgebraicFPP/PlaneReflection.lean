import AlgebraicFPP.FrameReflection
import ClassicalFPP.SectionSixMatrixCongruence
import ClassicalFPP.SectionSixCompactGrading

/-! Reflection in a coordinate of an oriented compact plane. -/

noncomputable section
open Matrix
open scoped Matrix Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrthogonalReflection
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

local notation "N" => OrthogonalCompactIndex E I F K
local notation "D" => realOrthogonalSignatureMatrix E I F K
local notation "T" => signatureRotationMatrix E I F K
local notation "c" => signatureCompactWeight E I F K

variable (a : I → ℝ) (b : K → ℝ)


def firstAxis : (I ⊕ K) → (N)
  | .inl i => .inl (.inr (.inl i))
  | .inr k => .inr (.inr (.inl k))

def secondAxis : (I ⊕ K) → (N)
  | .inl i => .inl (.inr (.inr i))
  | .inr k => .inr (.inr (.inr k))

local notation "u₁" => firstAxis E I F K
local notation "u₂" => secondAxis E I F K

theorem axis_form (z : N) : axisFlip z * (D) = (D) * axisFlip z := by
  ext i j
  rw [axisFlip,diagonal_mul,mul_diagonal]
  by_cases h : i = j
  · subst j; exact mul_comm _ _
  have hd : (D) i j = 0 := by
    rcases i with i|i <;> rcases j with j|j <;>
      simp_all [realOrthogonalSignatureMatrix,fromBlocks,Matrix.one_apply]
  rw [hd,mul_zero,zero_mul]

def flipReal (z : N) :
    skewAdjointMatricesLieSubalgebra (D) ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra (D) :=
  orthogonalFormCongruence (D) (D) (axisFlip z)
    (invertibleOfRightInverse _ _ (axisFlip_square z))
    (by rw [axisFlip_transpose,axis_form,Matrix.mul_assoc,axisFlip_square,Matrix.mul_one])

theorem flipReal_val (z : N) (X : skewAdjointMatricesLieSubalgebra (D)) :
    (flipReal E I F K z X).val = axisFlip z * X.val * axisFlip z :=
  orthogonalFormCongruence_val_of_inverse (D) (D) (axisFlip z)
    (invertibleOfRightInverse _ _ (axisFlip_square z))
    (by rw [axisFlip_transpose,axis_form,Matrix.mul_assoc,axisFlip_square,Matrix.mul_one])
    (axisFlip z) (axisFlip_square z) X

/-- The infinitesimal counterclockwise rotation in the prescribed plane. -/
def plane (p : I ⊕ K) : skewAdjointMatricesLieSubalgebra (D) :=
  signatureRotation E I F K (fun i ↦ (Pi.single p 1 : I ⊕ K → ℝ) (.inl i))
    (fun k ↦ (Pi.single p 1 : I ⊕ K → ℝ) (.inr k))

theorem plane_val (p : I ⊕ K) :
    (plane E I F K p).val = Matrix.of (fun i j ↦
      if i = (u₂) p ∧ j = (u₁) p then (1 : ℝ)
      else if i = (u₁) p ∧ j = (u₂) p then -1 else 0) := by
  ext i j
  rcases p with p|p <;> rcases i with (i|i|i)|(i|i|i) <;>
    rcases j with (j|j|j)|(j|j|j) <;>
    simp [plane,signatureRotation,signatureRotationMatrix,compactRowRotation,
      compactPairRotation,Matrix.fromBlocks,diagonal_apply,Pi.single_apply,firstAxis,secondAxis]
  all_goals split_ifs <;> simp_all

theorem flipReal_plane (p q : I ⊕ K) :
    flipReal E I F K ((u₁) p) (plane E I F K q) =
      if q = p then -plane E I F K q else plane E I F K q := by
  apply Subtype.ext
  rw [flipReal_val,apply_ite Subtype.val]
  have he : (u₁) q = (u₁) p ↔ q = p := by cases p <;> cases q <;> simp [firstAxis]
  have hn : (u₂) q ≠ (u₁) p := by cases p <;> cases q <;> simp [firstAxis,secondAxis]
  change axisFlip ((u₁) p) * (plane E I F K q).val * axisFlip ((u₁) p) =
    if q = p then -(plane E I F K q).val else (plane E I F K q).val
  rw [plane_val,axisFlip]
  ext i j
  rw [mul_diagonal,diagonal_mul,of_apply]
  by_cases h : i = (u₂) q ∧ j = (u₁) q
  · obtain ⟨hi,hj⟩ := h
    subst i; subst j
    by_cases hq : q = p
    · subst q
      simp [hn]
    · simp [hn,he,hq]
  by_cases h' : i = (u₁) q ∧ j = (u₂) q
  · obtain ⟨hi,hj⟩ := h'
    subst i; subst j
    by_cases hq : q = p
    · subst q
      simp [hn,h]
    · simp [h,hn,he,hq]
  by_cases hq : q = p
  · subst q
    simp [h,h']
  · simp [h,h',hq]

end ClassicalFPP.OrthogonalReflection

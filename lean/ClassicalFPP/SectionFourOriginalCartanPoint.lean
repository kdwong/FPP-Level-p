import ClassicalFPP.SectionFourOriginalCartanPair
import ClassicalFPP.SectionFourCompactPointsEquivalence
import ClassicalFPP.CartanCompactKillingForm

/-! The algebraic compact point realizing the symplectic Cartan involution. -/

noncomputable section

open CategoryTheory Matrix LieAlgebra ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

variable (n : ℕ)

local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "P" => originalSymplecticCartanPair n
local notation "K" => symplecticComplexCompact (I := Fin n)
local notation "J" => Matrix.J (Fin n) ℂ
local notation "Points" => WithConv (A →ₐ[ℂ] ℂ)

private def compactCartanMatrix : K :=
  ⟨SymplecticGroup.symJ (Fin n) ℂ, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩

/-- The algebraic compact point represented by the matrix `J`. -/
def originalCartanCompactPoint : Points :=
  (compactSymplecticDefiningPointsEquiv n).symm (compactCartanMatrix n)

private theorem originalCartanCompactPoint_matrix :
    (compactSymplecticDefiningPoints n (originalCartanCompactPoint n)).val.val = J :=
  congrArg (fun h : K ↦ h.val.val)
    ((compactSymplecticDefiningPointsEquiv n).apply_symm_apply (compactCartanMatrix n))

theorem originalCartanCompactPoint_central (q : Points) :
    originalCartanCompactPoint n * q = q * originalCartanCompactPoint n := by
  let E := compactSymplecticDefiningPointsEquiv n
  apply E.injective
  rw [map_mul, map_mul, show E (originalCartanCompactPoint n) = compactCartanMatrix n from
    E.apply_symm_apply (compactCartanMatrix n)]
  apply Subtype.ext
  exact (Subgroup.mem_centralizer_singleton_iff.mp (E q).property).symm

private theorem originalCartanCompactPoint_inv_matrix :
    (compactSymplecticDefiningPoints n (originalCartanCompactPoint n)⁻¹).val.val = -J := by
  let k := originalCartanCompactPoint n
  let E := compactSymplecticDefiningPoints n
  have hk : E k * E k⁻¹ = 1 :=
    (map_mul E k k⁻¹).symm.trans ((congrArg E (mul_inv_cancel k)).trans (map_one E))
  have h : J * (E k⁻¹).val.val = 1 := by
    rw [← originalCartanCompactPoint_matrix n]
    exact congrArg (fun h : K ↦ h.val.val) hk
  calc
    _ = ((-J) * J) * (E k⁻¹).val.val := by
      rw [Matrix.neg_mul, Matrix.J_squared, neg_neg, Matrix.one_mul]
    _ = -J := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

/-- Conjugation by the compact point is the original complexified
Cartan involution. -/
theorem originalCartanCompactPoint_adjoint (X : g) :
    atPoint (originalCartanCompactPoint n).ofConv (P).pairCoordinates.adjoint X =
      complexificationLieEquiv (P).theta X := by
  apply (symplecticComplexification (I := Fin n)).injective
  apply Subtype.ext
  change (symplecticComplexification
    (atPoint (originalCartanCompactPoint n).ofConv (compactOriginalAdjoint n) X)).val =
      (symplecticComplexification (complexificationLieEquiv (P).theta X)).val
  rw [compactOriginalAdjoint_atPoint, originalCartanCompactPoint_matrix,
    originalCartanCompactPoint_inv_matrix, ← symplecticNegativeTranspose_eq_J_conjugation]
  exact (symplecticComplexification_theta (P).theta (fun _ ↦ rfl) X).symm

end ClassicalFPP.SectionFour

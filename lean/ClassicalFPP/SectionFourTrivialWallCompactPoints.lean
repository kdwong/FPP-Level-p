import ClassicalFPP.SectionFourLemma47MatrixBlockPoints
import ClassicalFPP.SectionFourTrivialWallCompactRestriction
import ClassicalFPP.RationalCompactFactor
import ClassicalFPP.ProductTensorEigenvectors
import ClassicalFPP.SectionFourTrivialExchangeLieBlock
import ClassicalFPP.SectionFiveCompactAtoms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorGroupDecomposition

noncomputable section

open LieAlgebra Representation WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct MonoidAlgebra

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

variable {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (label : Fin n → J) (a : J)

local notation:max "G" j:arg => (Matrix.GeneralLinearGroup {i : Fin n // label i = j} ℂ)
local notation "H" => (∀ j : {j : J // j ≠ a}, G (j.val))

/-- Split off the active general linear block from the product of the
other blocks. All evaluations are in the original matrix coordinates. -/
def matrixBlockPoints_activeEquiv : matrixBlockPoints label ≃* G a × H where
  toFun g := (g a, fun j ↦ g j.val)
  invFun g j := if h : j = a then h.symm ▸ g.1 else g.2 ⟨j,h⟩
  left_inv g := by
    funext j
    by_cases h : j = a
    · subst j; simp
    · simp [h]
  right_inv g := by
    apply Prod.ext
    · simp
    · funext j
      simp [j.property]
  map_mul' g h := rfl

/-- The active block of the framed wall point is the corresponding
submatrix of the conjugated native compact point. The same formula
holds for the other blocks. -/
theorem framedWallPoint_blockMatrix
    (y : Fin n → ℝ) (Q : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (j : WithConv ((ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y) →ₐ[ℂ] ℂ) →*
      matrixBlockPoints label)
    (hj : ∀ p, matrixBlockPointsEmbedding label (j p) =
      Q⁻¹ * lemma47SignedWallNativePoint y p * Q)
    (p : WithConv ((ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y) →ₐ[ℂ] ℂ)) :
    (j p a).val = (Q⁻¹ * lemma47SignedWallNativePoint y p * Q).val.submatrix
      Subtype.val Subtype.val := by
  ext u v
  change (j p a).val u v = (Q⁻¹ * lemma47SignedWallNativePoint y p * Q).val u.val v.val
  rw [← hj, matrixBlockPointsEmbedding_apply]
  rcases u with ⟨u,hu⟩
  rcases v with ⟨v,hv⟩
  subst a
  rw [dif_pos hv.symm]

/-- A second compact coordinate frame conjugates the actual block
point homomorphism. The resulting intertwiner on a compact type is
its action by the change of frame. -/
theorem framedWallPoint_changeFrame
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (matrixBlockPoints label) V)
    (j : K →* matrixBlockPoints label) (h : matrixBlockPoints label) :
    let j' := (MulAut.conj h⁻¹).toMonoidHom.comp j
    ∃ F : Representation.Equiv (ρ.comp j') (ρ.comp j), ∀ v, F v = ρ h v := by
  intro j'
  let E : V ≃ₗ[ℂ] V := LinearEquiv.ofLinearMap (ρ h) (ρ h⁻¹)
    (by change ρ h * ρ h⁻¹ = 1; rw [← map_mul,mul_inv_cancel,map_one])
    (by change ρ h⁻¹ * ρ h = 1; rw [← map_mul,inv_mul_cancel,map_one])
  refine ⟨Representation.Equiv.mk E (fun k ↦ LinearMap.ext fun v ↦ ?_),fun _ ↦ rfl⟩
  change ρ h (ρ (j' k) v) = ρ (j k) (ρ h v)
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul]
  have he : h * j' k = j k * h := by
    change h * (h⁻¹ * j k * (h⁻¹)⁻¹) = _
    rw [inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  rw [he]

end ClassicalFPP.SectionFour

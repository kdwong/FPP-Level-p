import ClassicalFPP.SectionFiveQuaternionicCompactDifferential
import ClassicalFPP.SectionFiveQuaternionicCompactLeviEvaluation

/-! The prescribed symplectic matrix identifies all complex points of the original compact factor. -/

noncomputable section
open Matrix WithConv Langlands.ClassicalAndExceptionalGroups ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (r : ℕ)
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r
local notation "E" => toSymplecticBlocks r ℂ

private def complexPointMatrixHom : WithConv (B →ₐ[ℂ] ℂ) →*
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  (E).toMonoidHom.comp (rationalDefiningPointMatrix (quaternionicCompactDefiningRepresentation r))

private theorem complexPointMatrixHom_apply (p : WithConv (B →ₐ[ℂ] ℂ)) :
    complexPointMatrixHom r p = E ((quaternionicCompactUniversal r).val.map p.ofConv) := by
  change E (rationalDefiningPointMatrix (quaternionicCompactDefiningRepresentation r) p) = _
  rw [rationalDefiningPointMatrix_eq, quaternionicCompactDefiningRepresentation_coefficients]

/-- The defining matrix homomorphism on every complex algebraic point. -/
def quaternionicCompactSymplecticPointHom : WithConv (B →ₐ[ℂ] ℂ) →*
    Matrix.symplecticGroup (Fin r) ℂ :=
  (complexPointMatrixHom r).codRestrict _ (fun p ↦ by
    rw [complexPointMatrixHom_apply]
    have h := SymplecticGroup.map_mem (quaternionicCompactUniversal_symplectic r) p.ofConv
    rwa [toSymplecticBlocks_map] at h)

theorem quaternionicCompactSymplecticPointHom_matrix (p : WithConv (B →ₐ[ℂ] ℂ)) :
    (quaternionicCompactSymplecticPointHom r p).val =
      E ((quaternionicCompactUniversal r).val.map p.ofConv) :=
  complexPointMatrixHom_apply r p

theorem quaternionicCompactSymplecticPointHom_injective :
    Function.Injective (quaternionicCompactSymplecticPointHom r) := by
  intro p q h
  have hm := congrArg (fun g : Matrix.symplecticGroup (Fin r) ℂ ↦ g.val) h
  rw [quaternionicCompactSymplecticPointHom_matrix,
    quaternionicCompactSymplecticPointHom_matrix] at hm
  apply WithConv.ext
  exact quaternionicCompactUpperCoordinate_ext r ((E).injective hm)

theorem quaternionicCompactSymplecticPointHom_eval (g : Matrix.symplecticGroup (Fin r) ℂ) :
    quaternionicCompactSymplecticPointHom r (toConv (quaternionicCompactComplexEval r g)) = g := by
  apply Subtype.ext
  rw [quaternionicCompactSymplecticPointHom_matrix]
  exact quaternionicCompactComplexEval_matrix r g

/-- All complex points of the original compact factor, with their
original multiplication, are the prescribed complex symplectic group. -/
def quaternionicCompactSymplecticPointEquiv : WithConv (B →ₐ[ℂ] ℂ) ≃*
    Matrix.symplecticGroup (Fin r) ℂ :=
  MulEquiv.ofBijective (quaternionicCompactSymplecticPointHom r)
    ⟨quaternionicCompactSymplecticPointHom_injective r,
      fun g ↦ ⟨toConv (quaternionicCompactComplexEval r g), quaternionicCompactSymplecticPointHom_eval r g⟩⟩

theorem quaternionicCompactSymplecticPointEquiv_symm (g : Matrix.symplecticGroup (Fin r) ℂ) :
    (quaternionicCompactSymplecticPointEquiv r).symm g =
      toConv (quaternionicCompactComplexEval r g) := by
  apply (quaternionicCompactSymplecticPointEquiv r).injective
  exact ((quaternionicCompactSymplecticPointEquiv r).apply_symm_apply g).trans
    (quaternionicCompactSymplecticPointHom_eval r g).symm

end ClassicalFPP.SectionFive

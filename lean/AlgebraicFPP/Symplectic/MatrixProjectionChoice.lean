import ClassicalFPP.SectionFourMatrixInfinitesimalProjection
import ClassicalFPP.SectionFourMatrixShiftedCharacter

/-! The central character of a matrix parameter is independent of the
choice of projection satisfying the lower triangular congruence. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped Classical TensorProduct

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ M
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

theorem matrixShiftedCartanCharacter_eq
    (π π' : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie n))
    (hπ : IsMatrixLowerCartanProjection n π) (hπ' : IsMatrixLowerCartanProjection n π')
    (Λ : Fin n → ℂ) :
    matrixShiftedCartanCharacter n π Λ = matrixShiftedCartanCharacter n π' Λ := by
  ext z : 1
  let η := fun i ↦ Λ i - matrixStandardRho n i
  let v := compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n η) 1
  obtain ⟨l, hl, hcartan, hlower⟩ := matrixVerma_highest_coefficient n η
  let A : U →ₐ[ℂ] Module.End ℂ (matrixVerma n η) := Algebra.lsmul ℂ ℂ (matrixVerma n η)
  let d := A.toLieHom.comp (ι : M →ₗ⁅ℂ⁆ U)
  have hd : UniversalEnvelopingAlgebra.lift ℂ d = A :=
    ((UniversalEnvelopingAlgebra.lift_unique ℂ d A).mp rfl).symm
  have h (p : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie n))
      (hp : IsMatrixLowerCartanProjection n p) :
      l (z.val • v) = matrixCartanEvaluation n η (p z) := by
    have he := enveloping_evaluation_of_positive_congruence
      (matrixDiagonalLie n) (matrixLowerStrictLie n) d l (matrixCartanLieCharacter n η)
      (fun X x ↦ hlower X x) (fun H x ↦ hcartan H x) z.val (p z) (hp z) v
    rw [hd] at he
    change l (z.val • v) = matrixCartanEvaluation n η (p z) • l v at he
    rw [hl, smul_eq_mul, mul_one] at he
    exact he
  exact (h π hπ).symm.trans (h π' hπ')

end ClassicalFPP.SectionFour

import ClassicalFPP.MatrixCentralCongruence
import AlgebraicFPP.SeparatingInfinitesimal

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ

instance matrixDiagonal_trivial : LieModule.IsTrivial (matrixDiagonalLie n) (matrixDiagonalLie n) :=
  ⟨fun X Y ↦ Subtype.ext (matrix_lie_eq_zero_of_isDiag X.property Y.property)⟩

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] (E : g ≃ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ)

theorem matrixCartanEvaluation_eq (η : Fin n → ℂ) :
    matrixCartanEvaluation n η = cartanEnvelopingEvaluation (matrixRowWeight n η) := by
  apply EnvelopingCoaction.algHom_ext_ι
  intro X
  rw [matrixCartanEvaluation,UniversalEnvelopingAlgebra.lift_ι_apply,
    cartanEnvelopingEvaluation_ι]
  rfl

/-- The central character with prescribed unshifted diagonal weight
in the lower triangular Borel. -/
def matrixDiagonalCharacter (η : Fin n → ℂ) :
    Subalgebra.center ℂ (U g) →ₐ[ℂ] ℂ :=
  (matrixCartanEvaluation n η).comp
    ((lowerCartanProjection n).comp (envelopingCenterMapOfLieEquiv E))

theorem matrix_character_of_functional
    {V K : Type} [AddCommGroup V] [Module ℂ V]
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (a : K → V →ₗ[ℂ] V) (f : Module.Dual ℂ V)
    (η : Fin n → ℂ)
    (hsep : ∀ v w, (∀ k, f (a k v) = f (a k w)) → v = w)
    (hcen : ∀ (z : Subalgebra.center ℂ (U g)) k v,
      a k (UniversalEnvelopingAlgebra.lift ℂ d z.val v) =
        UniversalEnvelopingAlgebra.lift ℂ d z.val (a k v))
    (hw : ∀ (X : matrixDiagonalLie n) v,
      f (d (E.symm X.val) v) = matrixRowWeight n η X * f v)
    (hn : ∀ (X : matrixLowerStrictLie n) v, f (d (E.symm X.val) v) = 0) :
    HasInfinitesimalCharacter d (matrixDiagonalCharacter (g := g) n E η) := by
  refine ABPTV.infinitesimal_character_of_separating_functional d a f
    (E.symm.toLieHom.comp (matrixDiagonalLie n).incl)
    (E.symm.toLieHom.comp (matrixLowerStrictLie n).incl)
    (matrixRowWeight n η) hsep hcen hw hn _ (fun z ↦ ?_)
  refine ⟨_,?_,matrix_central_congruence n E z⟩
  rw [← matrixCartanEvaluation_eq]
  rfl

end ClassicalFPP.SectionFour

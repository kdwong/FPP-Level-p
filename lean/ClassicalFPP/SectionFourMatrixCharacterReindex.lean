import ClassicalFPP.SectionFourMatrixPermutationCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterLieEquiv

/-! Matrix reindexing preserves the entire infinitesimal character. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- Reindexing a matrix action retains its exact full central character. -/
theorem matrix_hasInfinitesimalCharacter_reindex
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ
      (Matrix (Fin n) (Fin n) ℂ)) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter d χ) (σ : Equiv.Perm (Fin n)) :
    HasInfinitesimalCharacter (d.comp (Matrix.reindexLieEquiv σ).toLieHom) χ := by
  have h := hχ.comp_lieEquiv (Matrix.reindexLieEquiv σ)
  have he : χ.comp (envelopingCenterMapOfLieEquiv (Matrix.reindexLieEquiv σ)) = χ := by
    ext z
    exact congrArg χ (Subtype.ext (matrixPermutation_envelopingCenter_fixed n σ z))
  rwa [he] at h

end ClassicalFPP.SectionFour

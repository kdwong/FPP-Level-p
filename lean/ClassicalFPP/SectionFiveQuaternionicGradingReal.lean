import AlgebraicFPP.ImaginaryCompact
import ClassicalFPP.SectionFiveQuaternionicContentGrading

/-! The original content grading is the imaginary multiple of a compact real element. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra ClassicalFPP.SectionFour ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε

theorem quaternionicDiagonalGrading_conjugation (a : I → ℝ) :
    complexificationConjugation g₀ (quaternionicDiagonalGrading ε hε a) =
      -quaternionicDiagonalGrading ε hε a := by
  let z := quaternionicDiagonalGrading ε hε a
  let H := (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ)
  have hs : star ((E) z).val = ((E) z).val := by
    rw [quaternionicDiagonalGrading_matrix]
    change star (symplecticLevi (Matrix.diagonal (fun i ↦ (a i : ℂ)))).val =
      (symplecticLevi (Matrix.diagonal (fun i ↦ (a i : ℂ)))).val
    rw [symplecticLevi_diagonal_matrix]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [Matrix.star_apply, nativeSignedDiagonal, hij, eq_comm]
  have ht := quaternionicSymplecticComplexification_theta ε hε z
  rw [quaternionicDiagonalGrading_theta] at ht
  apply (E).injective
  change (E) (complexificationConjugation g₀ z) = (E) (-z)
  rw [map_neg]
  apply Subtype.ext
  change ((E) (complexificationConjugation g₀ z)).val = -((E) z).val
  calc
    _ = -H * star ((E) z).val * H := quaternionicSymplecticComplexification_conjugation ε hε z
    _ = -(H * ((E) z).val * H) := by rw [hs]; simp only [Matrix.neg_mul]
    _ = _ := congrArg Neg.neg ht.symm

theorem quaternionicDiagonalGrading_imaginary_compact (a : I → ℝ) :
    ∃ X : fixedLieSubalgebra (quaternionicSymplecticCartan ε hε),
      quaternionicDiagonalGrading ε hε a = Complex.I ⊗ₜ[ℝ] (X : g₀) :=
  imaginary_compact_of_involutions _ _ (quaternionicDiagonalGrading_theta ε hε a)
    (quaternionicDiagonalGrading_conjugation ε hε a)

theorem quaternionicContentGrading_imaginary_compact {p q : ℕ} (α : Weight p) (β : Weight q) :
    ∃ X : fixedLieSubalgebra (quaternionicSymplecticCartan (signaturePlaneSign (Fin p) (Fin q))
        (signaturePlaneSign_square (Fin p) (Fin q))),
      quaternionicContentGrading α β = Complex.I ⊗ₜ[ℝ]
        (X : quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  quaternionicDiagonalGrading_imaginary_compact _ _ _

end ClassicalFPP.SectionFive

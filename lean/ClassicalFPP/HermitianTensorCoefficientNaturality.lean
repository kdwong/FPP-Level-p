import ClassicalFPP.PairHermitianTensorTranspose
import ClassicalFPP.PairTensorCoinvariantAdjunction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.Representations

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (K T X : Representations.{u} P)

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "Kb" => conjugateModule K γ hB

/-- Hermitian tensor transposition turns a map on the dual coefficient into
precomposition by the original map on the other tensor coefficient. -/
theorem tensorHermitianTranspose_postcompose {X' : Representations.{u} P} (a : X' ⟶ X)
    (f : tensorProduct K T hB ⟶ (D).obj (op X)) :
    tensorHermitianTranspose γ hB hP K T X' (f ≫ (D).map a.op) =
      tensorRightFactorMap hB (Kb) a ≫ tensorHermitianTranspose γ hB hP K T X f := by
  apply hom_ext
  apply TensorProduct.ext'
  intro k x
  obtain ⟨k, rfl⟩ := (ConjugateSpace.of K.V).surjective k
  apply restrictedHermitianEvaluation_injective T γ hB hP
  apply LinearMap.ext
  intro t
  change restrictedHermitianEvaluation T γ hB hP
      (linearMap (tensorHermitianTranspose γ hB hP K T X' (f ≫ (D).map a.op))
        (ConjugateSpace.of K.V k ⊗ₜ[ℂ] x)) t =
    restrictedHermitianEvaluation T γ hB hP
      (linearMap (tensorHermitianTranspose γ hB hP K T X f)
        (ConjugateSpace.of K.V k ⊗ₜ[ℂ] linearMap a x)) t
  rw [tensorHermitianTranspose_evaluation γ hB hP K T X' (f ≫ (D).map a.op) k x t,
    tensorHermitianTranspose_evaluation γ hB hP K T X f k (linearMap a x) t]
  exact congrArg conj (restrictedHermitianDualFunctor_evaluation γ hB hP a
    (linearMap f (k ⊗ₜ[ℂ] t)) x)

/-- Hermitian tensor transposition turns precomposition in the first coefficient
into postcomposition by the rational Hermitian dual map. -/
theorem tensorHermitianTranspose_precompose_factor {T' : Representations.{u} P} (a : T' ⟶ T)
    (f : tensorProduct K T hB ⟶ (D).obj (op X)) :
    tensorHermitianTranspose γ hB hP K T' X (tensorRightFactorMap hB K a ≫ f) =
      tensorHermitianTranspose γ hB hP K T X f ≫ (D).map a.op := by
  apply hom_ext
  apply TensorProduct.ext'
  intro k x
  obtain ⟨k, rfl⟩ := (ConjugateSpace.of K.V).surjective k
  apply restrictedHermitianEvaluation_injective T' γ hB hP
  apply LinearMap.ext
  intro t
  erw [tensorHermitianTranspose_evaluation γ hB hP K T' X
    (tensorRightFactorMap hB K a ≫ f) k x t]
  change conj (restrictedHermitianEvaluation X γ hB hP
      (linearMap f (k ⊗ₜ[ℂ] linearMap a t)) x) =
    restrictedHermitianEvaluation T' γ hB hP
      (linearMap ((D).map a.op)
        (linearMap (tensorHermitianTranspose γ hB hP K T X f)
          (ConjugateSpace.of K.V k ⊗ₜ[ℂ] x))) t
  exact (tensorHermitianTranspose_evaluation γ hB hP K T X f k x (linearMap a t)).symm.trans
    (restrictedHermitianDualFunctor_evaluation γ hB hP a
      (linearMap (tensorHermitianTranspose γ hB hP K T X f)
        (ConjugateSpace.of K.V k ⊗ₜ[ℂ] x)) t).symm

end ClassicalFPP.Representations

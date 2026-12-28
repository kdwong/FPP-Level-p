import ClassicalFPP.PairHermitianDualExact

noncomputable section

open CategoryTheory Opposite ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]

/-- The usual rational Hermitian evaluation, with its domain stated as the
object of the Hermitian dual functor. -/
def restrictedHermitianFunctorEvaluation (X : Representations.{u} P) (γ : PairConjugation P)
    (hB : AlgebraicPointsSeparate B) (hP : EnvelopingCoaction.PreservesBracket P.adjoint) :
    ((restrictedHermitianDualFunctor γ hB hP).obj (op X)).V →ₗ[ℂ] FullHermitianDual X.V :=
  restrictedHermitianEvaluation X γ hB hP

/-- Functorial Hermitian evaluation is natural in the original module. -/
theorem restrictedHermitianFunctorEvaluation_naturality
    (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) {X Y : Representations.{u} P}
    (f : X ⟶ Y) (t : ((restrictedHermitianDualFunctor γ hB hP).obj (op Y)).V) (v : X.V) :
    restrictedHermitianFunctorEvaluation X γ hB hP
        (linearMap ((restrictedHermitianDualFunctor γ hB hP).map f.op) t) v =
      restrictedHermitianFunctorEvaluation Y γ hB hP t (linearMap f v) :=
  restrictedHermitianDualFunctor_evaluation γ hB hP f t v

/-- Every morphism into the rational Hermitian dual defines a pairing
invariant under the prescribed compact conjugation. -/
theorem restrictedHermitianFunctorEvaluation_compact
    (X : Representations.{u} P) (γ : PairConjugation P)
    (hB : AlgebraicPointsSeparate B)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (f : X ⟶ restrictedHermitianDual X γ hB hP)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (v w : X.V) :
    restrictedHermitianFunctorEvaluation X γ hB hP
        (linearMap f (atPoint p.ofConv X.coaction w))
        (atPoint (γ.coordinate.point p).ofConv X.coaction v) =
      restrictedHermitianFunctorEvaluation X γ hB hP (linearMap f w) v := by
  have hf := atPoint_natural p.ofConv (linearMap f) (morphism_intertwines f).2.symm w
  change restrictedHermitianEvaluation X γ hB hP
      (linearMap f (atPoint p.ofConv X.coaction w))
      (atPoint (γ.coordinate.point p).ofConv X.coaction v) =
    restrictedHermitianEvaluation X γ hB hP (linearMap f w) v
  rw [← hf, restrictedHermitianDual_atPoint, ← atPoint_convMul,
    γ.coordinate.point_inv, inv_mul_cancel, atPoint_convOne]

end ClassicalFPP.Representations

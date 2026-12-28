import ClassicalFPP.HermitianInductionCompactEvaluation
import ClassicalFPP.CompactLieHermitianConjugation

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.PairHecke ClassicalFPP.Representations
open ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

/-- A square of linear maps into restricted Hermitian duals commutes
if its evaluations agree on all vectors. -/
private theorem dual_square_of_evaluations
    {Y Y' D D' X : Type*} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Y'] [Module ℂ Y'] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup D'] [Module ℂ D'] [AddCommGroup X] [Module ℂ X]
    (E : D →ₗ[ℂ] D') (F : Y →ₗ[ℂ] Y') (a g : Y →ₗ[ℂ] D) (k : Y' →ₗ[ℂ] D')
    (e : D →ₗ[ℂ] FullHermitianDual X) (e' : D' →ₗ[ℂ] FullHermitianDual X)
    (he : Function.Injective e') (ha : a = g)
    (hE : ∀ d x, e' (E d) x = e d x)
    (hk : ∀ y x, e (g y) x = e' (k (F y)) x) :
    E.comp a = k.comp F := by
  subst a
  exact LinearMap.ext fun y ↦ he (LinearMap.ext fun x ↦ (hE (g y) x).trans (hk y x))

set_option allowUnsafeReducibility true in
attribute [local reducible] Representations.restrictLieFunctor Representations.inflate
  Representations.restrictCompact Representations.restrictCompactFunctor Langlands.HarishChandra.ofActions

universe u

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a fixed compact restriction the equality of the comparison square
can be tested on evaluations of its adjoint morphisms. -/
theorem compact_square_of_mate_evaluations
    {A B k X : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing k] [LieAlgebra ℂ k] [AddCommGroup X] [Module ℂ X]
    {P : GKCoordinates A k} [P.Presentation] {K : GKCoordinates B k} [K.Presentation]
    (r : GKCoordinates.CompactRestriction P K)
    (G : Representations.{u} K ⥤ Representations.{u} P)
    (a : restrictCompactFunctor r ⊣ G)
    {Y Y' : Representations.{u} P} {W W' : Representations.{u} K}
    (φ : Y ⟶ G.obj W) (ψ : Y' ⟶ G.obj W') (F : Y ⟶ Y') (E : W ⟶ W')
    (g : Y.V →ₗ[ℂ] W.V)
    (e : W.V →ₗ[ℂ] FullHermitianDual X) (e' : W'.V →ₗ[ℂ] FullHermitianDual X)
    (he' : Function.Injective e')
    (hg : linearMap ((a.homEquiv Y W).symm φ) = g)
    (hE : ∀ d x, e' (linearMap E d) x = e d x)
    (hk : ∀ y x, e (g y) x =
      e' (linearMap ((a.homEquiv Y' W').symm ψ) (linearMap F y)) x) :
    φ ≫ G.map E = F ≫ ψ := by
  apply adjunction_square_of_mates a
  apply hom_ext
  exact dual_square_of_evaluations (linearMap E) (linearMap F)
    (linearMap ((a.homEquiv Y W).symm φ)) g (linearMap ((a.homEquiv Y' W').symm ψ))
    e e' he' hg hE hk

end ClassicalFPP.ProperThetaStableParabolic

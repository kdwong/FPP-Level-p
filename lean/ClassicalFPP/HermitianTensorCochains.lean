import ClassicalFPP.PairHermitianTensorEquiv

noncomputable section

open CategoryTheory Opposite
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.Representations

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (K : ChainComplex (Representations.{u} P) ℕ) (T X : Representations.{u} P)

local notation "KT" => Functor.obj (Functor.mapHomologicalComplex (tensorRight T hB) (ComplexShape.down ℕ)) K
local notation "KX" => Functor.obj (Functor.mapHomologicalComplex
  (conjugateFunctor γ hB ⋙ tensorRight X hB) (ComplexShape.down ℕ)) K
local notation "DX" => restrictedHermitianDual X γ hB hP
local notation "DT" => restrictedHermitianDual T γ hB hP
local notation "A" => ChainComplex.linearYonedaObj (KT) ℤ (DX)
local notation "C" => ChainComplex.linearYonedaObj (KX) ℤ (DT)

set_option backward.isDefEq.respectTransparency false in
/-- Tensor Hermitian transposition identifies the two standard Hom cochain
complexes as additive complexes, with the conjugate differential on the tensor factor. -/
def tensorHermitianCochainIso : (A) ≅ (C) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (tensorHermitianTransposeAddEquiv γ hB hP (K.X n) T X).toIntLinearEquiv.toModuleIso) ?_
  intro i j hij
  rw [ChainComplex.linearYonedaObj_d, ChainComplex.linearYonedaObj_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change (tensorRight X hB).map (conjugatePairMap γ hB (K.d j i)) ≫
      tensorHermitianTranspose γ hB hP (K.X i) T X f =
    tensorHermitianTranspose γ hB hP (K.X j) T X ((tensorRight T hB).map (K.d j i) ≫ f)
  exact (tensorHermitianTranspose_precompose γ hB hP (K.X i) T X (K.d j i) f).symm

/-- The cochain comparison evaluates by the original trilinear Hermitian transpose. -/
theorem tensorHermitianCochainIso_evaluation (n : ℕ)
    (f : (KT).X n ⟶ DX) (k : (K.X n).V) (x : X.V) (t : T.V) :
    restrictedHermitianEvaluation T γ hB hP
        (linearMap ((tensorHermitianCochainIso γ hB hP K T X).hom.f n f)
          (ConjugateSpace.of (K.X n).V k ⊗ₜ[ℂ] x)) t =
      conj (restrictedHermitianEvaluation X γ hB hP (linearMap f (k ⊗ₜ[ℂ] t)) x) :=
  tensorHermitianTranspose_evaluation γ hB hP (K.X n) T X f k x t

end ClassicalFPP.Representations

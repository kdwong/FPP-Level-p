import ClassicalFPP.HermitianCochainCoefficientNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite WithConv
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local irreducible] hermitianResolutionTransposeCochainIso
  restrictedHermitianDual_injectiveResolution

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (X : Representations.{u} P) (R : ProjectiveResolution X)

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "I" => restrictedHermitianDual_injectiveResolution γ hB hP l hl h₁ X R
local notation "τ" => hermitianResolutionTransposeCochainIso γ hB hP l hl h₁ X R
set_option maxHeartbeats 800000 in
/-- Ordinary Hermitian transposition identifies the actual two coefficient
cochain sequences, using one fixed projective resolution and its actual dual. -/
def hermitianTransposeCoefficientSequenceIso (S : ShortComplex (Representations.{u} P)) :
    S.op.map (injectiveHomCochainFunctor ℤ (I)) ≅
      (S.op.map (D)).map (homCochainFunctor ℤ R.complex) := by
  refine ShortComplex.isoMk (τ S.X₃) (τ S.X₂) (τ S.X₁) ?_ ?_
  · change (τ S.X₃).hom ≫
        linearYonedaObjPostcomp (R := ℤ) R.complex ((D).map S.g.op) =
      injectiveExtCochainPrecomp (R := ℤ) (I) S.g ≫ (τ S.X₂).hom
    exact (hermitianResolutionTransposeCochainIso_naturality γ hB hP l hl h₁ X R S.g).symm
  · change (τ S.X₂).hom ≫
        linearYonedaObjPostcomp (R := ℤ) R.complex ((D).map S.f.op) =
      injectiveExtCochainPrecomp (R := ℤ) (I) S.f ≫ (τ S.X₁).hom
    exact (hermitianResolutionTransposeCochainIso_naturality γ hB hP l hl h₁ X R S.f).symm

variable (S : ShortComplex (Representations.{u} P)) (hS : S.ShortExact)

local notation "hA" => injectiveHomCochainFunctor_map_shortExact ℤ (I) S hS
local notation "hBSeq" => projectiveHomCochainFunctor_map_shortExact ℤ R.complex R.projective
  (S.op.map (D)) (restrictedHermitianDual_shortExact γ hB hP l hl h₁ S hS)

set_option maxHeartbeats 800000 in
/-- The established ordinary Hermitian cochain transpose commutes with the
actual coefficient cohomology connecting morphisms in every degree. -/
theorem hermitianTransposeConnecting_naturality (n : ℕ) :
    ShortComplex.ShortExact.δ (hA) n (n + 1) rfl ≫
        HomologicalComplex.homologyMap (τ S.X₃).hom (n + 1) =
      HomologicalComplex.homologyMap (τ S.X₁).hom n ≫
        ShortComplex.ShortExact.δ (hBSeq) n (n + 1) rfl :=
  HomologicalComplex.HomologySequence.δ_naturality
    (hermitianTransposeCoefficientSequenceIso γ hB hP l hl h₁ X R S).hom
    (hA) (hBSeq) n (n + 1) rfl

end ClassicalFPP.Representations

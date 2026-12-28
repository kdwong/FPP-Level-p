import ClassicalFPP.HermitianNativeExtConnecting

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite WithConv
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "tr" => restrictedHermitianTranspose γ hB hP

variable (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (X : Representations.{u} P) (R : ProjectiveResolution X)

local notation "I" => restrictedHermitianDual_injectiveResolution γ hB hP l hl h₁ X R

/-- The established cochain transpose, with its source expressed using
the actual dual injective resolution. -/
def hermitianResolutionTransposeCochainIso (T : Representations.{u} P) :
    injectiveExtCochains (R := ℤ) (I) T ≅
      R.complex.linearYonedaObj ℤ ((D).obj (op T)) := by
  unfold injectiveExtCochains restrictedHermitianDual_injectiveResolution
  exact hermitianTransposeCochainIso γ hB hP R.complex T

local notation "τ" => hermitianResolutionTransposeCochainIso γ hB hP l hl h₁ X R

/-- The actual resolution cochain transpose is natural in the source coefficient. -/
theorem hermitianResolutionTransposeCochainIso_naturality {T₁ T₂ : Representations.{u} P}
    (a : T₁ ⟶ T₂) :
    injectiveExtCochainPrecomp (R := ℤ) (I) a ≫ (τ T₁).hom =
      (τ T₂).hom ≫ linearYonedaObjPostcomp (R := ℤ) R.complex ((D).map a.op) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change tr (a ≫ f) = tr f ≫ (D).map a.op
  exact restrictedHermitianTranspose_precompose γ hB hP a f

variable [HasExt.{u} (Representations.{u} P)]

/-- The existing ordinary Ext transpose retains its exact defining formula
under the actual resolution cochain isomorphism. -/
theorem hermitianExtTransposeEquiv_resolution_apply (T : Representations.{u} P) (n : ℕ)
    (ξ : Abelian.Ext T ((D).obj (op X)) n) :
    hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R n ξ =
      (projectiveHomologyIsoExt (R := ℤ) R ((D).obj (op T)) n).hom
        (HomologicalComplex.homologyMap (τ T).hom n
          ((injectiveHomologyIsoExt (R := ℤ) (I) T n).inv ξ)) := rfl

end ClassicalFPP.Representations

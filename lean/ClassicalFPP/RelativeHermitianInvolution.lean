import ClassicalFPP.RelativeHermitianTensorCochains
import ClassicalFPP.RelativeAugmentationEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped ComplexConjugate

namespace ClassicalFPP.LieCochain

set_option allowUnsafeReducibility true in
attribute [local irreducible] relativeTensorHermitianCochainIso

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (γ : PairConjugation P)
  (T X : Representations.{u} P)

local notation "K" => relativePairComplex H P Q hP hi hB hinc hder
local notation "KT" => Functor.obj (Functor.mapHomologicalComplex
  (tensorRight T hB) (ComplexShape.down ℕ)) (K)
local notation "DX" => restrictedHermitianDual X γ hB hP
local notation "τ" => relativeTensorHermitianCochainIso H P Q hP hi hB hinc hder hQ γ T X
local notation "σ" => relativeTensorHermitianCochainIso H P Q hP hi hB hinc hder hQ γ X T

/-- Interchanging the coefficients and transposing twice gives the original
actual relative cochain in every degree. -/
theorem relativeTensorHermitianCochainIso_swap_apply (n : ℕ) (f : (KT).X n ⟶ DX) :
    (σ).hom.f n ((τ).hom.f n f) = f := by
  apply relativePairTensor_hom_ext H P Q hP hi hB hinc hder T (DX) n
  intro v t
  apply restrictedHermitianEvaluation_injective X γ hB hP
  apply LinearMap.ext
  intro x
  have h₁ := relativeTensorHermitianCochainIso_evaluation
    H P Q hP hi hB hinc hder hQ γ X T n ((τ).hom.f n f) v t x
  have h₂ := relativeTensorHermitianCochainIso_evaluation
    H P Q hP hi hB hinc hder hQ γ T X n f (fun i ↦ γ.lie (v i)) x t
  have hv : (fun i ↦ H.toSubmodule.mkQ (γ.lie (γ.lie (v i)))) =
      (fun i ↦ H.toSubmodule.mkQ (v i)) :=
    funext fun i ↦ congrArg H.toSubmodule.mkQ (γ.involutive (v i))
  have h := h₁.trans (congrArg conj h₂)
  dsimp only at h
  rw [hv] at h
  rw [starRingEnd_self_apply] at h
  convert h using 1 <;> rfl

/-- The swapped actual relative Hermitian cochain isomorphism is the inverse
of the original isomorphism. -/
theorem relativeTensorHermitianCochainIso_swap : (σ) = (τ).symm := by
  apply Iso.ext
  apply (cancel_epi (τ).hom).mp
  change (τ).hom ≫ (σ).hom = (τ).hom ≫ (τ).inv
  rw [Iso.hom_inv_id]
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact relativeTensorHermitianCochainIso_swap_apply H P Q hP hi hB hinc hder hQ γ T X n f

/-- The induced maps on actual relative cohomology are inverse after
interchanging the coefficient modules. -/
theorem relativeTensorHermitianCochainIso_homology_swap (n : ℕ)
    (η : (ChainComplex.linearYonedaObj (KT) ℤ (DX)).homology n) :
    HomologicalComplex.homologyMap (σ).hom n
      (HomologicalComplex.homologyMap (τ).hom n η) = η := by
  rw [relativeTensorHermitianCochainIso_swap H P Q hP hi hB hinc hder hQ γ T X]
  change (HomologicalComplex.homologyMapIso (τ) n).inv
    ((HomologicalComplex.homologyMapIso (τ) n).hom η) = η
  exact congrArg (fun f ↦ f η) (HomologicalComplex.homologyMapIso (τ) n).hom_inv_id

end ClassicalFPP.LieCochain

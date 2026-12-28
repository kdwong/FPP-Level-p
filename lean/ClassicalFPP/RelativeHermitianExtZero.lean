import ClassicalFPP.RelativeAugmentationEvaluation
import ClassicalFPP.RelativeHermitianTensorCochains
import ClassicalFPP.HermitianExtTranspose

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.Representations Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.LieCochain

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (γ : PairConjugation P)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (T X : Representations.{u} P)

local notation "RT" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ T l hl h₁
local notation "RX" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ X l hl h₁
local notation "DX" => restrictedHermitianDual X γ hB hP
local notation "DT" => restrictedHermitianDual T γ hB hP
local notation "τ" => relativeTensorHermitianCochainIso H P Q hP hi hB hinc hder hQ γ T X
local notation "tr" => restrictedHermitianTranspose γ hB hP

/-- Relative Hermitian transposition carries the actual augmented degree-zero
cochain of a morphism to the augmented cochain of its ordinary transpose. -/
theorem relativeTensorHermitianCochainIso_augmentation (f : T ⟶ DX) :
    (τ).hom.f 0 ((RT).π.f 0 ≫ f) = (RX).π.f 0 ≫ tr f := by
  apply relativePairTensor_hom_ext H P Q hP hi hB hinc hder X (DT) 0
  intro v x
  apply restrictedHermitianEvaluation_injective T γ hB hP
  apply LinearMap.ext
  intro t
  have h := relativeTensorHermitianCochainIso_evaluation H P Q hP hi hB hinc hder hQ γ
    T X 0 ((RT).π.f 0 ≫ f) v x t
  have ht := relativePairProjectiveResolutionArbitrary_π_generator_zero H P Q hP hi hB hinc hder
    hQ l hl h₁ T (fun i ↦ γ.lie (v i)) t
  have hx := relativePairProjectiveResolutionArbitrary_π_generator_zero H P Q hP hi hB hinc hder
    hQ l hl h₁ X v x
  have hf : linearMap ((RT).π.f 0 ≫ f)
      (compactLieInducedGenerator H (relativeExteriorGKModule H P Q hP hi hB hinc hder 0).action
        (exteriorPower.ιMulti ℂ 0 (fun i ↦ H.toSubmodule.mkQ (γ.lie (v i)))) ⊗ₜ[ℂ] t) =
        linearMap f t := congrArg (linearMap f) ht
  have hx' : linearMap ((RX).π.f 0 ≫ tr f)
      (compactLieInducedGenerator H (relativeExteriorGKModule H P Q hP hi hB hinc hder 0).action
        (exteriorPower.ιMulti ℂ 0 (fun i ↦ H.toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] x) =
        linearMap (tr f) x := congrArg (linearMap (tr f)) hx
  exact h.trans ((congrArg (fun z ↦ conj (restrictedHermitianEvaluation X γ hB hP z x)) hf).trans
    ((restrictedHermitianTranspose_evaluation γ hB hP f x t).symm.trans
      (congrArg (fun z ↦ restrictedHermitianEvaluation T γ hB hP z t) hx').symm))

variable [HasExt.{u} (Representations.{u} P)]

local notation "K" => relativePairComplex H P Q hP hi hB hinc hder
local notation "MT" => ChainComplex.linearYonedaObj (Functor.obj
  (Functor.mapHomologicalComplex (tensorRight T hB) (ComplexShape.down ℕ)) (K)) ℤ (DX)
local notation "MX" => ChainComplex.linearYonedaObj (Functor.obj
  (Functor.mapHomologicalComplex (tensorRight X hB) (ComplexShape.down ℕ)) (K)) ℤ (DT)

/-- On every degree-zero class, the actual standard relative comparison agrees
with the existing ordinary Hermitian Ext transpose, with normalization one. -/
theorem hermitianExtTransposeEquiv_relative_zero (η : (MT).homology 0) :
    hermitianExtTransposeEquiv γ hB hP l hl h₁ X T (RX) 0
        ((projectiveHomologyIsoExt (R := ℤ) (RT) (DX) 0).hom η) =
      (projectiveHomologyIsoExt (R := ℤ) (RX) (DT) 0).hom
        (HomologicalComplex.homologyMap (τ).hom 0 η) := by
  obtain ⟨α, hα⟩ := (ModuleCat.epi_iff_surjective ((MT).homologyπ 0)).mp inferInstance η
  let f₀ := (MT).iCycles 0 α
  have hf₀ : (RT).complex.d 1 0 ≫ f₀ = 0 :=
    congrArg (fun F ↦ F α) ((MT).iCycles_d 0 1)
  obtain ⟨f, hf⟩ := CokernelCofork.IsColimit.desc' (RT).isColimitCokernelCofork f₀ hf₀
  change (RT).π.f 0 ≫ f = f₀ at hf
  let θ := HomologicalComplex.cyclesMap (τ).hom 0 α
  have ht : (MX).iCycles 0 θ = (τ).hom.f 0 f₀ :=
    congrArg (fun F ↦ F α) (HomologicalComplex.cyclesMap_i (τ).hom 0)
  have hθ : (MX).iCycles 0 θ = (RX).π.f 0 ≫ tr f :=
    ht.trans ((congrArg ((τ).hom.f 0) hf.symm).trans
      (relativeTensorHermitianCochainIso_augmentation H P Q hP hi hB hinc hder hQ γ l hl h₁ T X f))
  have hp := projectiveHomologyIsoExt_apply_cycle_zero (R := ℤ) (RT) (DX) α f hf.symm
  have hq := projectiveHomologyIsoExt_apply_cycle_zero (R := ℤ) (RX) (DT) θ (tr f) hθ
  have hh : HomologicalComplex.homologyMap (τ).hom 0 ((MT).homologyπ 0 α) =
      (MX).homologyπ 0 θ :=
    congrArg (fun F ↦ F α) (HomologicalComplex.homologyπ_naturality (τ).hom 0)
  calc
    _ = hermitianExtTransposeEquiv γ hB hP l hl h₁ X T (RX) 0 (Abelian.Ext.mk₀ f) :=
      congrArg (hermitianExtTransposeEquiv γ hB hP l hl h₁ X T (RX) 0)
        ((congrArg (projectiveHomologyIsoExt (R := ℤ) (RT) (DX) 0).hom hα.symm).trans hp)
    _ = Abelian.Ext.mk₀ (tr f) := hermitianExtTransposeEquiv_mk₀ γ hB hP l hl h₁ X T (RX) f
    _ = (projectiveHomologyIsoExt (R := ℤ) (RX) (DT) 0).hom ((MX).homologyπ 0 θ) := hq.symm
    _ = _ := congrArg (projectiveHomologyIsoExt (R := ℤ) (RX) (DT) 0).hom
      (hh.symm.trans (congrArg (HomologicalComplex.homologyMap (τ).hom 0) hα))

end ClassicalFPP.LieCochain

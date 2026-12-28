import ClassicalFPP.RelativePairTensorEvaluation
import ClassicalFPP.ZuckermanHomExtComparison

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule ClassicalFPP.Representations
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

set_option allowUnsafeReducibility true in
attribute [local irreducible] zuckermanFunctor

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (hred : IsLinearlyReductive.{u} B)
  {P' : GKCoordinates A g} [P'.Presentation] (r : GKCoordinates.CompactRestriction P' P)
  (hP' : EnvelopingCoaction.PreservesBracket P'.adjoint)
  (hfull : Function.Surjective P'.inclusion) (hAred : IsLinearlyReductive.{u} A)
  (T : Representations.{u} P') [FiniteDimensional ℂ T.V] (V : Representations.{u} P)
  (I : CategoryTheory.InjectiveResolution V) (n : ℕ)

local notation "Tr" => Functor.obj (restrictCompactFunctor r) T
local instance restrictedCompactFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "Γ" => zuckermanFunctor (Q := P) hP' r.coordinate.toCoalgHom.toLinearMap
local notation "RΓ" => zuckermanDerived hP' hP r.coordinate.toCoalgHom.toLinearMap
local notation "K" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ)) I.cocomplex
local notation "J" => relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred (Tr)
local notation "N" => injectiveExtCochains (R := ℂ) I (Tr)
local notation "M" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (J)) ℂ V
local notation "Y" => Functor.obj (tensorRight (finiteDualModule hB (Tr)) hB) V
local notation "L" => relativePairCochainComplex H P Q hP hi hB hinc hder (Y) hQ
local notation "κ" => relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred (Tr) V
local notation "rel" => zuckermanCompactHomIsoRelativeCohomology H P Q hP hi hB hinc hder hQ hred
  r hP' hfull hAred T V I n

set_option backward.isDefEq.respectTransparency false in
/-- The actual relative multiplicity image has a cocycle whose evaluation is the
standard projective representative of the prescribed adjunction-counit Ext class. -/
theorem exists_zuckermanCompactHomIsoRelativeCohomology_cocycles
    (f : T ⟶ ((RΓ) n).obj V) :
    letI : EnoughInjectives (Representations.{u} P) := enoughInjectives hP
    letI : HasExt.{u} (Representations.{u} P) :=
      @hasExt_of_enoughInjectives (Representations.{u} P) _ _
        (inferInstanceAs (LocallySmall.{u} (Representations.{u} P))) _
    ∀ (β : T ⟶ (K).cycles n),
      β ≫ (K).homologyπ n = f ≫ (I.isoRightDerivedObj (Γ) n).hom →
      ∃ (α : (N).cycles n) (θ : (M).cycles n) (γ : (L).cycles n),
        (rel).hom f = (L).homologyπ n γ ∧
        (N).iCycles n α = (restrictCompactFunctor r).map (β ≫ (K).iCycles n) ≫
          (restrictCompactZuckermanAdjunction r hP').counit.app (I.cocomplex.X n) ∧
        (projectiveHomologyIsoExt (R := ℂ) (J) V n).hom ((M).homologyπ n θ) =
          (injectiveHomologyIsoExt (R := ℂ) I (Tr) n).hom ((N).homologyπ n α) ∧
        (L).iCycles n γ = (κ).hom.f n ((M).iCycles n θ) ∧
        ∀ (v : Fin n → g) (t : (Tr).V),
          tensorDualEval hB (Tr) V (((L).iCycles n γ).val v) t =
            linearMap ((M).iCycles n θ)
              (compactLieInducedGenerator H (relativeExteriorGKModule H P Q hP hi hB hinc hder n).action
                (exteriorPower.ιMulti ℂ n (fun i ↦ H.toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] t) := by
  letI : EnoughInjectives (Representations.{u} P) := enoughInjectives hP
  letI : HasExt.{u} (Representations.{u} P) :=
    @hasExt_of_enoughInjectives (Representations.{u} P) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} P))) _
  intro β hβ
  obtain ⟨α, θ, hθ, hα, hc⟩ := exists_zuckermanCompactHomIsoProjective_cocycles
    r hP' hP hfull hAred T V I (J) n f β hβ
  let γ := HomologicalComplex.cyclesMap (κ).hom n θ
  have hγ : (L).iCycles n γ = (κ).hom.f n ((M).iCycles n θ) :=
    congrArg (fun q ↦ q θ) (HomologicalComplex.cyclesMap_i (κ).hom n)
  refine ⟨α, θ, γ, ?_, hα, hc, hγ, ?_⟩
  · change HomologicalComplex.homologyMap (κ).hom n
        ((zuckermanCompactHomIsoProjective hP' hP r hfull hAred T V I (J) n).hom f) = _
    rw [hθ]
    exact congrArg (fun q ↦ q θ) (HomologicalComplex.homologyπ_naturality (κ).hom n)
  · intro v t
    rw [hγ]
    exact relativePairTensorCochainIso_hom_eval H P Q hP hi hB hinc hder hQ hred (Tr) V n _ v t

end ClassicalFPP.LieCochain

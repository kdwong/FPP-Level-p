import ClassicalFPP.ZuckermanRelativeCocycleEvaluation

noncomputable section

set_option quotPrecheck false

open CategoryTheory CochainComplex.HomComplex ClassicalFPP.RationalComodule ClassicalFPP.Representations
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

/-- A homotopy of shifted maps gives a coboundary of the corresponding
cochains in the unshifted complex of morphisms. -/
theorem homotopy_homComplex_coboundary
    {C : Type*} [Category C] [Preadditive C] {K L : CochainComplex C ℤ}
    (n : ℤ) {f g : K ⟶ L⟦n⟧} (H : Homotopy f g) :
    ∃ b : CochainComplex.HomComplex.Cochain K L (n - 1),
      δ (n - 1) n b =
        (Cocycle.equivHomShift f).1 - (Cocycle.equivHomShift g).1 := by
  let e := Cochain.rightShiftAddEquiv K L n n 0 (zero_add n)
  let k := Cochain.ofHomotopy H
  refine ⟨n.negOnePow • k.rightUnshift (n - 1) (by omega), ?_⟩
  rw [δ_units_smul, Cochain.δ_rightUnshift k (n - 1) (by omega) n 0 (zero_add n),
    smul_smul, Int.units_mul_self, one_smul, δ_ofHomotopy H]
  change e.symm (Cochain.ofHom f - Cochain.ofHom g) =
    e.symm (Cochain.ofHom f) - e.symm (Cochain.ofHom g)
  exact e.symm.map_sub _ _

end ClassicalFPP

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
private local instance counitRestrictedCompactFinite : FiniteDimensional ℂ (Tr).V :=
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
  r hP' hfull hAred T V I (n + 1)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative representative and the adjunction-counit representative
are joined by a homotopy after augmentation to the injective resolution. -/
theorem exists_zuckermanCompactHomIsoRelativeCohomology_homotopy
    (f : T ⟶ ((RΓ) (n + 1)).obj V) :
    letI : EnoughInjectives (Representations.{u} P) := enoughInjectives hP
    letI : HasExt.{u} (Representations.{u} P) :=
      @hasExt_of_enoughInjectives (Representations.{u} P) _ _
        (inferInstanceAs (LocallySmall.{u} (Representations.{u} P))) _
    ∀ (β : T ⟶ (K).cycles (n + 1)),
      β ≫ (K).homologyπ (n + 1) = f ≫ (I.isoRightDerivedObj (Γ) (n + 1)).hom →
      ∃ (α : (N).cycles (n + 1)) (θ : (M).cycles (n + 1)) (γ : (L).cycles (n + 1)),
        (rel).hom f = (L).homologyπ (n + 1) γ ∧
        (N).iCycles (n + 1) α = (restrictCompactFunctor r).map (β ≫ (K).iCycles (n + 1)) ≫
          (restrictCompactZuckermanAdjunction r hP').counit.app (I.cocomplex.X (n + 1)) ∧
        (L).iCycles (n + 1) γ = (κ).hom.f (n + 1) ((M).iCycles (n + 1) θ) ∧
        (∀ (v : Fin (n + 1) → g) (t : (Tr).V),
          tensorDualEval hB (Tr) V (((L).iCycles (n + 1) γ).val v) t =
            linearMap ((M).iCycles (n + 1) θ)
              (compactLieInducedGenerator H (relativeExteriorGKModule H P Q hP hi hB hinc hder (n + 1)).action
                (exteriorPower.ιMulti ℂ (n + 1) (fun i ↦ H.toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] t)) ∧
        ∃ (hf : (J).complex.d (n + 2) (n + 1) ≫ (M).iCycles (n + 1) θ = 0)
          (hg : (N).iCycles (n + 1) α ≫ I.cocomplex.d (n + 1) (n + 2) = 0),
          Nonempty (Homotopy
            ((Cocycle.equivHomShift.symm (projectiveResolutionExtCocycle J (n + 1)
              ((M).iCycles (n + 1) θ) hf)) ≫ I.ι'⟦(n + 1 : ℤ)⟧')
            ((J).π' ≫ Cocycle.equivHomShift.symm (injectiveResolutionExtCocycle I (n + 1)
              ((N).iCycles (n + 1) α) hg))) := by
  letI : EnoughInjectives (Representations.{u} P) := enoughInjectives hP
  letI : HasExt.{u} (Representations.{u} P) :=
    @hasExt_of_enoughInjectives (Representations.{u} P) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} P))) _
  intro β hβ
  obtain ⟨α, θ, hθ, hα, hf, hg, hh⟩ := exists_zuckermanCompactHomIsoProjective_homotopy
    r hP' hP hfull hAred T V I (J) n f β hβ
  let γ := HomologicalComplex.cyclesMap (κ).hom (n + 1) θ
  have hγ : (L).iCycles (n + 1) γ = (κ).hom.f (n + 1) ((M).iCycles (n + 1) θ) :=
    congrArg (fun q ↦ q θ) (HomologicalComplex.cyclesMap_i (κ).hom (n + 1))
  refine ⟨α, θ, γ, ?_, hα, hγ, ?_, hf, hg, hh⟩
  · change HomologicalComplex.homologyMap (κ).hom (n + 1)
        ((zuckermanCompactHomIsoProjective hP' hP r hfull hAred T V I (J) (n + 1)).hom f) = _
    rw [hθ]
    exact congrArg (fun q ↦ q θ) (HomologicalComplex.homologyπ_naturality (κ).hom (n + 1))
  · intro v t
    rw [hγ]
    exact relativePairTensorCochainIso_hom_eval H P Q hP hi hB hinc hder hQ hred (Tr) V (n + 1) _ v t

end ClassicalFPP.LieCochain

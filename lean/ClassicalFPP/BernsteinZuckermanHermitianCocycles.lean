import ClassicalFPP.BernsteinZuckermanMiddleCocycles
import ClassicalFPP.HermitianExtComplexCocycles
import ClassicalFPP.DerivedHermitianExtReciprocity
import ClassicalFPP.RelativeHermitianComplexCycles
import ClassicalFPP.RelativeHermitianDeterminantEvaluation
import ClassicalFPP.DerivedHermitianExtCycleEvaluation

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct ComplexConjugate BigOperators

namespace ClassicalFPP.LieCochain

universe u

private theorem compactRelativeInverseCoefficient_lift
    {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation]
    (Q : GKCoordinates B H) [Q.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      P.adjoint.coact.comp H.incl.toLinearMap) (hB : AlgebraicPointsSeparate B)
    {Y₁ Y₂ : Representations.{u} P} (e : Y₁ ≅ Y₂) (n : ℕ)
    (v : (compactPairRelativeChainComplex H P Q hP hi hB Y₂).X n) :
    ∃ z : Chains g Y₁.V n,
      compactPairRelativeChainProjection H P Q hP hi hB Y₁ n z =
        ((Functor.mapIso (compactPairRelativeCoefficientFunctor H P Q hP hi hB) e).inv.f n) v :=
  compactPairRelativeChainProjection_surjective H P Q hP hi hB Y₁ n _

end ClassicalFPP.LieCochain

namespace ClassicalFPP.ProperThetaStableParabolic

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor zuckermanFunctor
  bernsteinCompactHomIsoRelativeHomology zuckermanCompactHomIsoProjective
  relativePairTensorCochainIso compactLeviUntwistedDualityCyclesMap
  projectiveHomologyIsoExt injectiveHomologyIsoExt hermitianExtTransposeEquiv

universe u
variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

local notation "KPair" => P.compactLiePair hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "r" => Q.compactLiePairRestriction hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hH" => Q.compactLeviTangentPair_full hC hB
local notation "hCred" => CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC
local notation "hBred" => CompactHecke.isLinearlyReductive_of_coalgebra_decomposition S hS j₀ hj₀ hB
local notation "l" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hl" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "h₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀

local instance hermitianCocycleInjectives : EnoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
  enoughInjectives hM

variable (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (γ : PairConjugation (Q.compactLieAtLeviGroup hC))
  (X : Representations.{u} (Q.compactLieAtLeviGroup hC)) (R : ProjectiveResolution X)
  (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)))
      (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC))) ≃ₗ[ℂ] ℂ)

local notation "Tr" => restrictCompact (r) T
local instance hermitianCocycleRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "HD" => restrictedHermitianDualFunctor γ hB hM
local notation "V" => Functor.obj (HD) (op X)
local notation "I" => restrictedHermitianDual_injectiveResolution γ hB hM (l) hl h₁ X R
local notation "Y" => Functor.obj (tensorRight (finiteDualModule hB (Tr)) hB) (V)
local notation "K" => compactPairRelativeChainComplex (H) (MPair) (HPair) hM hi hB (Y)
local notation "L" => relativePairCochainComplex (H) (MPair) (HPair) hM hi hB hinc hder (Y) hH
local notation "JT" => relativePairProjectiveResolutionTensor (H) (MPair) (HPair) hM hi hB hinc hder hH hBred (Tr)
local notation "M" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (JT)) ℂ (V)
local notation "N" => injectiveExtCochains (R := ℂ) (I) (Tr)
local notation "MR" => ChainComplex.linearYonedaObj R.complex ℂ (Functor.obj (HD) (op (Tr)))
local notation "BK" => bernsteinDerived D hD hDfin S hS hSfin (r) hK hM Q.degree
local notation "Γ" => zuckermanFunctor (Q := (MPair)) hK Q.restriction.toCoalgHom.toLinearMap
local notation "IC" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ))
  (CategoryTheory.InjectiveResolution.cocomplex (I))
local notation "b" => bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin (r)
  hK hM hC hB T (P.compactLiePair_full hC) i₀ h₀ (H) (HPair) hi hinc hder hH (l) hl h₁
  (V) (ProjectiveResolution.of (V)) Q.degree
local notation "p" => zuckermanCompactHomIsoProjective hK hM (r) (P.compactLiePair_full hC)
  hCred T (V) (I) (JT) Q.degree
local notation "e" => Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
  i₀ h₀ j₀ hj₀ T (V) ε
local notation "d" => Q.compactLeviUntwistedDualityCyclesMap hC hB S hS j₀ hj₀ (Y) ε
local notation "t" => relativePairTensorCochainIso (H) (MPair) (HPair) hM hi hB hinc hder hH hBred (Tr) (V)

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The determinant representative of the actual middle comparison has an Ext
transpose represented on the supplied resolution by the actual prescribed counit cocycle. -/
theorem exists_bernsteinZuckermanMiddle_hermitian_cocycles :
    letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin hM
    letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
        (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
    ∀ (f : T ⟶ (BK).obj (V)) (β : T ⟶ (IC).cycles Q.degree),
      β ≫ (IC).homologyπ Q.degree = ((e).hom f) ≫ ((I).isoRightDerivedObj (Γ) Q.degree).hom →
      ∃ (ξ : (K).cycles Q.degree) (θ : (M).cycles Q.degree)
        (α : (N).cycles Q.degree) (ψ : (MR).cycles Q.degree),
        (b).hom f = (K).homologyπ Q.degree ξ ∧
        (p).hom ((e).hom f) = (M).homologyπ Q.degree θ ∧
        (M).iCycles Q.degree θ = (t).inv.f Q.degree ((L).iCycles Q.degree ((d) ξ)) ∧
        (N).iCycles Q.degree α = (restrictCompactFunctor (r)).map (β ≫ (IC).iCycles Q.degree) ≫
          (restrictCompactZuckermanAdjunction (r) hK).counit.app ((I).cocomplex.X Q.degree) ∧
        hermitianExtTransposeEquiv γ hB hM (l) hl h₁ X (Tr) R Q.degree
            ((projectiveHomologyIsoExt (R := ℂ) (JT) (V) Q.degree).hom ((M).homologyπ Q.degree θ)) =
          (projectiveHomologyIsoExt (R := ℂ) R ((HD).obj (op (Tr))) Q.degree).hom
            ((MR).homologyπ Q.degree ψ) ∧
        (MR).iCycles Q.degree ψ = restrictedHermitianTranspose γ hB hM ((N).iCycles Q.degree α) ∧
        ∀ (x : (R.complex.X Q.degree).V) (v : (Tr).V),
          restrictedHermitianEvaluation (Tr) γ hB hM (linearMap ((MR).iCycles Q.degree ψ) x) v =
            conj (restrictedHermitianEvaluation (R.complex.X Q.degree) γ hB hM
              (linearMap ((N).iCycles Q.degree α) v) x) := by
  letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
  intro f β hβ
  obtain ⟨ξ, θ, α, hξ, hθ, ht, hα, hc⟩ := Q.exists_bernsteinZuckermanMiddle_counit_ext
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ T (V) (I) ε f β hβ
  obtain ⟨ψ, hψ, hψt, hψv⟩ := exists_hermitianExtTranspose_complex_cocycle
    γ hB hM (l) hl h₁ X (Tr) R Q.degree α
  exact ⟨ξ, θ, α, ψ, hξ, hθ, ht, hα,
    (congrArg (hermitianExtTransposeEquiv γ hB hM (l) hl h₁ X (Tr) R Q.degree) hc).trans hψ,
    hψt, hψv⟩

set_option allowUnsafeReducibility true in
attribute [local irreducible] restrictedHermitianDual_injectiveResolution zuckermanDerivedHomIso
  hermitianInductionComparison completedRestrictionDualIso derivedHermitianComparisonNatIso
  derivedHermitianExtHomEquiv bernsteinDerivedFormMap

variable (γK : PairConjugation (P.compactLiePair hC))
  (hLie : ∀ y, γK.lie y = γ.lie y)
  (hCoord : ∀ c, (Q.compactLiePairRestriction hC).coordinate (γK.coordinate.equiv c) =
    γ.coordinate.equiv ((Q.compactLiePairRestriction hC).coordinate c))

local notation "lC" => CompactHecke.localUnit D hD (Singleton.singleton i₀)
local notation "hlC" => CompactHecke.integralAtTrivial_left D hD i₀ h₀
local notation "h₁C" => CompactHecke.integralAtTrivial_one D hD i₀ h₀
local notation "RK" => zuckermanDerived hK hM Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "η" => hermitianInductionComparison (r) hK hM γK hC γ hB hLie hCoord
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin (r) hK hM)
  (completedRestrictionDualIso D hD hDfin S hS hSfin (r) hK hM hC hB)
local notation "δ" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin (r) hK hM
  γK hC γ hB (lC) hlC h₁C (l) hl h₁ (η) Q.degree
local notation "formMap" => bernsteinDerivedFormMap D hD hDfin S hS hSfin (r) hK hM γK hC γ hB
local notation "rec" => derivedHermitianExtHomEquiv D hD hDfin S hS hSfin (r) hK hM
  γK hC γ hB (lC) hlC h₁C (l) hl h₁ (η) X R Q.degree T
local notation "evExt" => derivedHermitianExtEvaluation D hD hDfin S hS hSfin (r) hK hM
  γK hC γ hB (lC) hlC h₁C (l) hl h₁ (η) X R Q.degree T

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The determinant cocycle represents exactly the reciprocal ordinary Ext
class of the actual induced pairing. -/
theorem exists_bernsteinZuckermanMiddle_induced_pairing :
    letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin hM
    letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
        (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
    letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
    ∀ (E : (BK) ≅ (RK)),
      (∀ (V₀ : Representations.{u} (Q.compactLieAtLeviGroup hC))
        (U : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ U.V]
        (g : U ⟶ (BK).obj V₀), g ≫ E.hom.app V₀ =
          (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
            i₀ h₀ j₀ hj₀ U V₀ ε).hom g) →
      ∀ (bX : X ⟶ (V)) (f : T ⟶ (BK).obj X),
      ∃ (ξ : (K).cycles Q.degree) (θ : (M).cycles Q.degree),
        (b).hom (f ≫ (BK).map bX) = (K).homologyπ Q.degree ξ ∧
        (p).hom ((e).hom (f ≫ (BK).map bX)) = (M).homologyπ Q.degree θ ∧
        (M).iCycles Q.degree θ = (t).inv.f Q.degree ((L).iCycles Q.degree ((d) ξ)) ∧
        (rec) (f ≫ (formMap) E (δ) bX) = hermitianExtTransposeEquiv γ hB hM (l) hl h₁ X (Tr) R Q.degree
          ((projectiveHomologyIsoExt (R := ℂ) (JT) (V) Q.degree).hom ((M).homologyπ Q.degree θ)) := by
  letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
  intro E hE bX f
  obtain ⟨ξ, θ, hξ, hθ, hdet⟩ := Q.exists_bernsteinZuckermanMiddle_projective_cycle
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ T (V) (I) ε (f ≫ (BK).map bX)
  have hw : (e).hom (f ≫ (BK).map bX) = f ≫ E.hom.app X ≫ (RK).map bX := by
    rw [← hE (V) T (f ≫ (BK).map bX), Category.assoc, E.hom.naturality]
  let qh := zuckermanDerivedHomIso hK hM (r) T (V) (I) Q.degree
  let ih := injectiveHomologyIsoExt (R := ℂ) (I) (Tr) Q.degree
  let pp := projectiveHomologyIsoExt (R := ℂ) (JT) (V) Q.degree
  have hp : (p).hom ≫ pp.hom = qh.hom ≫ ih.hom := by
    unfold zuckermanCompactHomIsoProjective zuckermanCompactHomIsoExt
    change ((qh.hom ≫ ih.hom) ≫ pp.inv) ≫ pp.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hθExt : pp.hom ((M).homologyπ Q.degree θ) = ih.hom (qh.hom ((e).hom (f ≫ (BK).map bX))) :=
    (congrArg pp.hom hθ.symm).trans (congrArg (fun F ↦ F ((e).hom (f ≫ (BK).map bX))) hp)
  have hθExt' : pp.hom ((M).homologyπ Q.degree θ) = ih.hom (qh.hom (f ≫ E.hom.app X ≫ (RK).map bX)) :=
    hθExt.trans (congrArg (fun a₀ : T ⟶ (RK).obj (V) ↦ ih.hom (qh.hom a₀)) hw)
  have hr := derivedHermitianExtHomEquiv_formMap D hD hDfin S hS hSfin (r) hK hM
    γK hC γ hB (lC) hlC h₁C (l) hl h₁ (η) X R Q.degree T E bX f
  exact ⟨ξ, θ, hξ, hθ, hdet,
    hr.trans (congrArg (hermitianExtTransposeEquiv γ hB hM (l) hl h₁ X (Tr) R Q.degree) hθExt'.symm)⟩

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual middle comparison is constructed with the fixed determinant
coordinate, and its determinant Ext class determines every induced pairing value. -/
theorem exists_bernsteinZuckermanMiddle_determinant_ext_pairing :
    letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin hM
    letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
        (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
    letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
    ∃ E : (BK) ≅ (RK),
      (∀ (V₀ : Representations.{u} (Q.compactLieAtLeviGroup hC))
        (U : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ U.V]
        (g : U ⟶ (BK).obj V₀), g ≫ E.hom.app V₀ =
          (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
            i₀ h₀ j₀ hj₀ U V₀ ε).hom g) ∧
      ∀ (bX : X ⟶ (V)) (f : T ⟶ (BK).obj X),
      ∃ (ξ : (K).cycles Q.degree) (θ : (M).cycles Q.degree),
        (b).hom (f ≫ (BK).map bX) = (K).homologyπ Q.degree ξ ∧
        (p).hom ((e).hom (f ≫ (BK).map bX)) = (M).homologyπ Q.degree θ ∧
        (M).iCycles Q.degree θ = (t).inv.f Q.degree ((L).iCycles Q.degree ((d) ξ)) ∧
        ∀ (u : T.V) (y : ((BK).obj X).V),
          restrictedHermitianFunctorEvaluation ((BK).obj X) γK hC hK
              (linearMap ((formMap) E (δ) bX) (linearMap f u)) y =
            (evExt) (hermitianExtTransposeEquiv γ hB hM (l) hl h₁ X (Tr) R Q.degree
              ((projectiveHomologyIsoExt (R := ℂ) (JT) (V) Q.degree).hom ((M).homologyπ Q.degree θ))) u y := by
  letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
  obtain ⟨E, hE⟩ := Q.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ ε
  refine ⟨E, hE, ?_⟩
  intro bX f
  obtain ⟨ξ, θ, hξ, hθ, hdet, hr⟩ :=
    Q.exists_bernsteinZuckermanMiddle_induced_pairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ T γ X R ε γK hLie hCoord E hE bX f
  refine ⟨ξ, θ, hξ, hθ, hdet, ?_⟩
  intro u y
  rw [← hr]
  unfold derivedHermitianExtEvaluation
  rw [AddEquiv.symm_apply_apply]
  rfl

local notation "JX" => relativePairProjectiveResolutionArbitrary
  (H) (MPair) (HPair) hM hi hB hinc hder hH X (l) hl h₁
local notation "MXrel" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (JX))
  ℂ (Functor.obj (HD) (op (Tr)))
local notation "τrel" => relativeTensorHermitianCochainIso
  (H) (MPair) (HPair) hM hi hB hinc hder hH γ (Tr) X
local notation "Zdeg" => relativeExteriorGKModule (H) (MPair) (HPair) hM hi hB hinc hder Q.degree

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The actual induced pairing has its reciprocal Ext class represented by
the prescribed standard relative transpose of its determinant cocycle.
The normalization is the proved real degree unit, and every exterior
generator evaluation is the actual conjugate determinant-cochain evaluation. -/
theorem exists_bernsteinZuckermanMiddle_relative_ext_pairing :
    letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin hM
    letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
        (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
    letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
    ∃ E : (BK) ≅ (RK),
      (∀ (V₀ : Representations.{u} (Q.compactLieAtLeviGroup hC))
        (U : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ U.V]
        (g : U ⟶ (BK).obj V₀), g ≫ E.hom.app V₀ =
          (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
            i₀ h₀ j₀ hj₀ U V₀ ε).hom g) ∧
      ∀ (bX : X ⟶ (V)) (f : T ⟶ (BK).obj X),
      ∃ (ξ : (K).cycles Q.degree) (θ : (M).cycles Q.degree) (ψ : (MXrel).cycles Q.degree),
        (b).hom (f ≫ (BK).map bX) = (K).homologyπ Q.degree ξ ∧
        (p).hom ((e).hom (f ≫ (BK).map bX)) = (M).homologyπ Q.degree θ ∧
        (M).iCycles Q.degree θ = (t).inv.f Q.degree ((L).iCycles Q.degree ((d) ξ)) ∧
        (MXrel).iCycles Q.degree ψ = (τrel).hom.f Q.degree ((M).iCycles Q.degree θ) ∧
        (rec) (f ≫ (formMap) E (δ) bX) = hermitianCohomologySign Q.degree •
          (projectiveHomologyIsoExt (R := ℂ) (JX) ((HD).obj (op (Tr))) Q.degree).hom
            ((MXrel).homologyπ Q.degree ψ) ∧
        (∀ (v : Fin Q.degree → P.k) (x : X.V) (t₀ : (Tr).V),
          restrictedHermitianEvaluation (Tr) γ hB hM
            (linearMap ((MXrel).iCycles Q.degree ψ)
              (compactLieInducedGenerator (H) (Zdeg).action
                (exteriorPower.ιMulti ℂ Q.degree (fun i ↦ (H).toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] x)) t₀ =
            conj (restrictedHermitianEvaluation X γ hB hM
              (tensorDualEval hB (Tr) (V)
                (((L).iCycles Q.degree ((d) ξ)).val (fun i ↦ γ.lie (v i))) t₀) x)) ∧
        ∀ (u₀ : T.V) (y : ((BK).obj X).V),
          restrictedHermitianFunctorEvaluation ((BK).obj X) γK hC hK
              (linearMap ((formMap) E (δ) bX) (linearMap f u₀)) y =
            (evExt) (hermitianCohomologySign Q.degree •
              (projectiveHomologyIsoExt (R := ℂ) (JX) ((HD).obj (op (Tr))) Q.degree).hom
                ((MXrel).homologyπ Q.degree ψ)) u₀ y := by
  letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
  obtain ⟨E, hE⟩ := Q.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ ε
  refine ⟨E, hE, ?_⟩
  intro bX f
  obtain ⟨ξ, θ, hξ, hθ, hdet, hr⟩ := Q.exists_bernsteinZuckermanMiddle_induced_pairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ T γ X R ε γK hLie hCoord E hE bX f
  obtain ⟨ψ, hψ, hExt⟩ := exists_hermitianExtTranspose_relative_complex_cocycle
    (H) (MPair) (HPair) hM hi hB hinc hder hH hBred γ (l) hl h₁ (Tr) X R Q.degree θ
  have hrec := hr.trans hExt
  refine ⟨ξ, θ, ψ, hξ, hθ, hdet, hψ, hrec, ?_, ?_⟩
  · intro v x t₀
    let w := compactLieInducedGenerator (H) (Zdeg).action
      (exteriorPower.ιMulti ℂ Q.degree (fun i ↦ (H).toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] x
    have he := congrArg (fun a : (JX).complex.X Q.degree ⟶ (HD).obj (op (Tr)) ↦
      restrictedHermitianEvaluation (Tr) γ hB hM (linearMap a w) t₀) hψ
    have hf := congrArg (fun a ↦ restrictedHermitianEvaluation (Tr) γ hB hM
      (linearMap ((τrel).hom.f Q.degree a) w) t₀) hdet
    exact he.trans (hf.trans (relativeHermitianTranspose_tensor_inv_eval
      (H) (MPair) (HPair) hM hi hB hinc hder hH hBred γ (Tr) X Q.degree
      ((L).iCycles Q.degree ((d) ξ)) v x t₀))
  · intro u₀ y
    have he := congrArg (fun a ↦ (evExt) a u₀ y) hrec
    unfold derivedHermitianExtEvaluation at he
    rw [AddEquiv.symm_apply_apply] at he
    convert he using 1 <;> rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] bernsteinFunctor

local notation "StdC" => Functor.obj (Functor.mapHomologicalComplex
  (bernsteinFunctor D hD hDfin S hS hSfin (r) hK hM) (ComplexShape.down ℕ))
  (ProjectiveResolution.complex (JX))
local notation "StdA" => bernsteinDerived_isoResolution D hD hDfin S hS hSfin
  (r) hK hM X (JX) Q.degree
local notation "evStd" => derivedHermitianExtEvaluation D hD hDfin S hS hSfin (r) hK hM
  γK hC γ hB (lC) hlC h₁C (l) hl h₁ (η) X (JX) Q.degree T
local notation "Wq" => P.k ⧸ LieSubalgebra.toSubmodule (H)
local notation "trQ" => trace_quotientAdjoint_eq_zero_of_normalizedIntegral (H) (MPair) (HPair)
  hM hi hB hinc hder hH (l) hl h₁ P.trace_ad_k
local notation "Yt" => tensorProduct
  (compactRelativeDualDeterminant (H) (MPair) (HPair) hM hi hB hinc hder (trQ)) (Y) hB
local notation "qco" => quotientAdjointComodule (H) (MPair) (HPair) hi hB
local notation "untwist" => Functor.mapIso
  (compactPairRelativeCoefficientFunctor (H) (MPair) (HPair) hM hi hB)
  (Q.compactLeviDeterminantUntwist hC hB (trQ) (Y) ε)

/-- The prescribed compact-unit generator in the standard Bernstein complex. -/
private def standardRelativeCompactGenerator (cut : Finset ι)
    (v : Fin Q.degree → P.k) (x : X.V) : ((StdC).X Q.degree).V :=
  bernsteinTmul D hD hDfin S hS hSfin (r) hK hM ((JX).complex.X Q.degree)
    (PairHecke.compactInclusion D hD hDfin (KPair) hK (CompactHecke.localUnit D hD cut))
    (compactLieInducedGenerator (H) (Zdeg).action
      (exteriorPower.ιMulti ℂ Q.degree (fun i ↦ (H).toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] x)

local notation "StdGen" => standardRelativeCompactGenerator Q D hD hDfin S hS hSfin hC hB j₀ hj₀ X

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor bernsteinDerived bernsteinDerived_isoResolution


set_option allowUnsafeReducibility true in
attribute [local semireducible] bernsteinFunctor

/-- The standard exterior generator with an arbitrary compact Hecke factor. -/
private def standardRelativeHeckeGenerator (a₀ : CompactHecke.algebra D)
    (v : Fin Q.degree → P.k) (x : X.V) : ((StdC).X Q.degree).V :=
  bernsteinTmul D hD hDfin S hS hSfin (r) hK hM ((JX).complex.X Q.degree)
    (PairHecke.compactInclusion D hD hDfin (KPair) hK a₀)
    (compactLieInducedGenerator (H) (Zdeg).action
      (exteriorPower.ιMulti ℂ Q.degree (fun i ↦ (H).toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] x)

local notation "StdHeckeGen" => standardRelativeHeckeGenerator Q D hD hDfin S hS hSfin hC hB j₀ hj₀ X

/-- Finite standard Hecke sums in the actual standard Bernstein term. -/
private def standardRelativeHeckeSum {α : Type*} (s : Finset α)
    (a₀ : α → CompactHecke.algebra D) (v : α → Fin Q.degree → P.k) (x : α → X.V) :
    ((StdC).X Q.degree).V := ∑ i ∈ s, (StdHeckeGen) (a₀ i) (v i) (x i)

local notation "StdHeckeSum" => standardRelativeHeckeSum Q D hD hDfin S hS hSfin hC hB j₀ hj₀ X

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The adjoint compact action on the argument of the Hermitian functional. -/
private def standardRelativeCompactArgument (a₀ : CompactHecke.algebra D) (u₀ : T.V) : T.V :=
  (ConjugateSpace.of T.V).symm
    (LinearMap.tensorComponent (CompactHecke.convolutionAntipode
      (a₀ : WithConv ((ℂ ⊗[ℝ] A₀) →ₗ[ℂ] ℂ))).ofConv
      (((conjugateFunctor γK hC).obj T).coact (ConjugateSpace.of T.V u₀)))

local notation "StdArg" => standardRelativeCompactArgument (D := D) (hC := hC) (T := T) (γK := γK)

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option backward.defeqAttrib.useBackward true in
/-- The actual middle pairing on a finite sum of standard compact Hecke
generators is explicit normalized determinant contraction. Only the total
sum is required to be a cycle; no projection threshold is assumed. -/
theorem exists_bernsteinZuckermanMiddle_standard_sum_pairing :
    letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin hM
    letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
        (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
    letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
    letI := rationalChainComodule (qco)
      (determinantCoefficientComodule (qco) (Y).coaction hB (Module.finrank ℂ (Wq))) Q.degree
    ∃ E : (BK) ≅ (RK),
      (∀ (V₀ : Representations.{u} (Q.compactLieAtLeviGroup hC))
        (U : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ U.V]
        (g : U ⟶ (BK).obj V₀), g ≫ E.hom.app V₀ =
          (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
            i₀ h₀ j₀ hj₀ U V₀ ε).hom g) ∧
      ∀ (bX : X ⟶ (V)) (f : T ⟶ (BK).obj X),
      ∃ (ξ : (K).cycles Q.degree) (ζ : Chains P.k (Yt).V Q.degree),
        (b).hom (f ≫ (BK).map bX) = (K).homologyπ Q.degree ξ ∧
        compactPairRelativeChainProjection (H) (MPair) (HPair) hM hi hB (Yt) Q.degree ζ =
          (untwist).inv.f Q.degree ((K).iCycles Q.degree ξ) ∧
        ∀ (u₀ : T.V) {α : Type*} (s : Finset α)
          (a₀ : α → CompactHecke.algebra D)
          (v : α → Fin Q.degree → P.k) (x : α → X.V)
          (z : ((StdC).cycles Q.degree).V),
          linearMap ((StdC).iCycles Q.degree) z =
            (StdHeckeSum) s a₀ v x →
          restrictedHermitianFunctorEvaluation ((BK).obj X) γK hC hK
              (linearMap ((formMap) E (δ) bX) (linearMap f u₀))
              (linearMap (StdA).inv (linearMap ((StdC).homologyπ Q.degree) z)) =
            hermitianCohomologySign Q.degree •
              ∑ i ∈ s, restrictedHermitianEvaluation X γ hB hM
                (tensorDualEval hB (Tr) (V)
                  (determinantChainContraction (Module.finrank ℂ (Wq)) Q.degree Q.degree
                    (CompactHecke.averageAtTrivial S hS j₀ (quotientChainMap (H).toSubmodule Q.degree ζ))
                    ((H).toSubmodule.mkQ ∘ (fun j ↦ γ.lie (v i j)))) ((StdArg) (a₀ i) u₀)) (x i) := by
  letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
  let RX : ProjectiveResolution X := (JX)
  have comparison := Q.exists_bernsteinZuckermanMiddle_relative_ext_pairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ T γ X RX ε γK hLie hCoord
  obtain ⟨E, hE, hPair⟩ := comparison
  refine ⟨E, hE, ?_⟩
  intro bX f
  let data := hPair bX f
  let ξ : (K).cycles Q.degree := data.choose
  let ψ : (MXrel).cycles Q.degree := data.choose_spec.choose_spec.choose
  have hdata := data.choose_spec.choose_spec.choose_spec
  have hξ := hdata.1
  have hterms := hdata.2.2.2.2.2.1
  have hvalues := hdata.2.2.2.2.2.2
  letI := rationalChainComodule (qco)
    (determinantCoefficientComodule (qco) (Y).coaction hB (Module.finrank ℂ (Wq))) Q.degree
  have lift := compactRelativeInverseCoefficient_lift
    (H) (MPair) (HPair) hM hi hB (Y₁ := (Yt)) (Y₂ := (Y))
      (Q.compactLeviDeterminantUntwist hC hB (trQ) (Y) ε) Q.degree ((K).iCycles Q.degree ξ)
  let ζ := lift.choose
  have hζ := lift.choose_spec
  have hdeg : Q.degree + Q.degree = Module.finrank ℂ (Wq) := by
    rw [Q.finrank_compactLeviTangentQuotient hC, two_mul]
  let dual := compactRelativeDualityTerm (H) (MPair) (HPair) hM hi hB hinc hder hH
    (Y) (trQ) S hS j₀ hj₀ hdeg
  have hd : (L).iCycles Q.degree ((d) ξ) =
      dual (compactPairRelativeChainProjection (H) (MPair) (HPair) hM hi hB (Yt) Q.degree ζ) := by
    have h := congrArg (fun k : (K).cycles Q.degree ⟶ (L).X Q.degree ↦ k ξ)
      (Q.compactLeviUntwistedDualityCyclesMap_i hC hB S hS j₀ hj₀ (Y) ε)
    have h' : (L).iCycles Q.degree ((d) ξ) =
        dual ((untwist).inv.f Q.degree ((K).iCycles Q.degree ξ)) := by
      convert h using 1 <;> rfl
    exact h'.trans (congrArg dual hζ.symm)
  refine ⟨ξ, ζ, hξ, hζ, ?_⟩
  intro u₀ α s a₀ v x z hz
  let w := fun i ↦ compactLieInducedGenerator (H) (Zdeg).action
    (exteriorPower.ιMulti ℂ Q.degree (fun j ↦ (H).toSubmodule.mkQ (v i j))) ⊗ₜ[ℂ] x i
  let y := linearMap (StdA).inv (linearMap ((StdC).homologyπ Q.degree) z)
  let χ := (projectiveHomologyIsoExt (R := ℂ) (JX) ((HD).obj (op (Tr))) Q.degree).hom
    ((MXrel).homologyπ Q.degree ψ)
  have hc := derivedHermitianExtEvaluation_sum_compact_generators
    D hD hDfin S hS hSfin (r) hK hM γK hC γ hB (lC) hlC h₁C (l) hl h₁
    hLie hCoord X (JX) Q.degree T ψ u₀ s a₀ w z (by
      with_unfolding_all exact hz)
  have he : (evStd) χ u₀ y =
      ∑ i ∈ s, restrictedHermitianEvaluation X γ hB hM
        (tensorDualEval hB (Tr) (V)
          (((L).iCycles Q.degree ((d) ξ)).val (fun j ↦ γ.lie (v i j)))
          ((StdArg) (a₀ i) u₀)) (x i) := by
    apply hc.trans
    apply Finset.sum_congr rfl
    intro i hmem
    exact (congrArg conj (hterms (v i) (x i) ((StdArg) (a₀ i) u₀))).trans
      (starRingEnd_self_apply _)
  calc
    _ = (evStd) (hermitianCohomologySign Q.degree • χ) u₀ y := hvalues u₀ y
    _ = hermitianCohomologySign Q.degree • (evStd) χ u₀ y :=
      derivedHermitianExtEvaluation_zsmul_unit D hD hDfin S hS hSfin (r) hK hM
        γK hC γ hB (lC) hlC h₁C (l) hl h₁ (η) X (JX) Q.degree T
        (hermitianCohomologySign Q.degree) χ u₀ y
    _ = hermitianCohomologySign Q.degree •
        ∑ i ∈ s, restrictedHermitianEvaluation X γ hB hM
          (tensorDualEval hB (Tr) (V)
            (((L).iCycles Q.degree ((d) ξ)).val (fun j ↦ γ.lie (v i j)))
            ((StdArg) (a₀ i) u₀)) (x i) :=
      congrArg (hermitianCohomologySign Q.degree • ·) he
    _ = _ := by
      apply congrArg (hermitianCohomologySign Q.degree • ·)
      apply Finset.sum_congr rfl
      intro i hmem
      exact congrArg (fun q ↦ restrictedHermitianEvaluation X γ hB hM
        (tensorDualEval hB (Tr) (V) q ((StdArg) (a₀ i) u₀)) (x i))
          ((congrArg (fun q ↦ q.val (fun j ↦ γ.lie (v i j))) hd).trans
            (compactRelativeDualityTerm_projection (H) (MPair) (HPair) hM hi hB hinc hder hH
              (Y) (trQ) S hS j₀ hj₀ hdeg ζ (fun j ↦ γ.lie (v i j))))


set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option backward.defeqAttrib.useBackward true in
/-- The actual middle induced pairing is the determinant contraction
after the actual relative quotient and normalized averaging, on every
sufficiently large standard compact-generator cycle. The same absolute
determinant representative works for all vectors and compact cuts. -/
theorem exists_bernsteinZuckermanMiddle_standard_scalar_pairing :
    letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin hM
    letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
        (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
    letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
    letI := rationalChainComodule (qco)
      (determinantCoefficientComodule (qco) (Y).coaction hB (Module.finrank ℂ (Wq))) Q.degree
    ∃ E : (BK) ≅ (RK),
      (∀ (V₀ : Representations.{u} (Q.compactLieAtLeviGroup hC))
        (U : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ U.V]
        (g : U ⟶ (BK).obj V₀), g ≫ E.hom.app V₀ =
          (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
            i₀ h₀ j₀ hj₀ U V₀ ε).hom g) ∧
      ∀ (bX : X ⟶ (V)) (f : T ⟶ (BK).obj X),
      ∃ (ξ : (K).cycles Q.degree) (ζ : Chains P.k (Yt).V Q.degree),
        (b).hom (f ≫ (BK).map bX) = (K).homologyπ Q.degree ξ ∧
        compactPairRelativeChainProjection (H) (MPair) (HPair) hM hi hB (Yt) Q.degree ζ =
          (untwist).inv.f Q.degree ((K).iCycles Q.degree ξ) ∧
        ∀ u₀ : T.V, ∃ cut₀ : Finset ι, ∀ cut, cut₀ ⊆ cut →
        ∀ (z : ((StdC).cycles Q.degree).V) (v : Fin Q.degree → P.k) (x : X.V),
          linearMap ((StdC).iCycles Q.degree) z = (StdGen) cut v x →
          restrictedHermitianFunctorEvaluation ((BK).obj X) γK hC hK
              (linearMap ((formMap) E (δ) bX) (linearMap f u₀))
              (linearMap (StdA).inv (linearMap ((StdC).homologyπ Q.degree) z)) =
            hermitianCohomologySign Q.degree • restrictedHermitianEvaluation X γ hB hM
              (tensorDualEval hB (Tr) (V)
                (determinantChainContraction (Module.finrank ℂ (Wq)) Q.degree Q.degree
                  (CompactHecke.averageAtTrivial S hS j₀ (quotientChainMap (H).toSubmodule Q.degree ζ))
                  ((H).toSubmodule.mkQ ∘ (fun i ↦ γ.lie (v i)))) u₀) x := by
  letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
  let RX : ProjectiveResolution X := (JX)
  have comparison := Q.exists_bernsteinZuckermanMiddle_relative_ext_pairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ T γ X RX ε γK hLie hCoord
  obtain ⟨E, hE, hPair⟩ := comparison
  refine ⟨E, hE, ?_⟩
  intro bX f
  let data := hPair bX f
  let ξ : (K).cycles Q.degree := data.choose
  let ψ : (MXrel).cycles Q.degree := data.choose_spec.choose_spec.choose
  have hdata := data.choose_spec.choose_spec.choose_spec
  have hξ := hdata.1
  have hterms := hdata.2.2.2.2.2.1
  have hvalues := hdata.2.2.2.2.2.2
  letI := rationalChainComodule (qco)
    (determinantCoefficientComodule (qco) (Y).coaction hB (Module.finrank ℂ (Wq))) Q.degree
  have lift := compactRelativeInverseCoefficient_lift
    (H) (MPair) (HPair) hM hi hB (Y₁ := (Yt)) (Y₂ := (Y))
      (Q.compactLeviDeterminantUntwist hC hB (trQ) (Y) ε) Q.degree ((K).iCycles Q.degree ξ)
  let ζ := lift.choose
  have hζ := lift.choose_spec
  have hdeg : Q.degree + Q.degree = Module.finrank ℂ (Wq) := by
    rw [Q.finrank_compactLeviTangentQuotient hC, two_mul]
  let dual := compactRelativeDualityTerm (H) (MPair) (HPair) hM hi hB hinc hder hH
    (Y) (trQ) S hS j₀ hj₀ hdeg
  have hd : (L).iCycles Q.degree ((d) ξ) =
      dual (compactPairRelativeChainProjection (H) (MPair) (HPair) hM hi hB (Yt) Q.degree ζ) := by
    have h := congrArg (fun k : (K).cycles Q.degree ⟶ (L).X Q.degree ↦ k ξ)
      (Q.compactLeviUntwistedDualityCyclesMap_i hC hB S hS j₀ hj₀ (Y) ε)
    have h' : (L).iCycles Q.degree ((d) ξ) =
        dual ((untwist).inv.f Q.degree ((K).iCycles Q.degree ξ)) := by
      convert h using 1 <;> rfl
    exact h'.trans (congrArg dual hζ.symm)
  refine ⟨ξ, ζ, hξ, hζ, ?_⟩
  intro u₀
  have evaluation := derivedHermitianExtEvaluation_projective_cycle_eventually
    D hD hDfin S hS hSfin (r) hK hM γK hC γ hB (lC) hlC h₁C (l) hl h₁
    hLie hCoord X (JX) Q.degree T ψ u₀
  let cut₀ := evaluation.choose
  have hcut := evaluation.choose_spec
  refine ⟨cut₀, ?_⟩
  intro cut hsub z v x hz
  let w := compactLieInducedGenerator (H) (Zdeg).action
    (exteriorPower.ιMulti ℂ Q.degree (fun i ↦ (H).toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] x
  let y := linearMap (StdA).inv (linearMap ((StdC).homologyπ Q.degree) z)
  let χ := (projectiveHomologyIsoExt (R := ℂ) (JX) ((HD).obj (op (Tr))) Q.degree).hom
    ((MXrel).homologyπ Q.degree ψ)
  have hc := hcut cut hsub z w hz
  have ht := hterms v x u₀
  have he : (evStd) χ u₀ y = restrictedHermitianEvaluation X γ hB hM
      (tensorDualEval hB (Tr) (V)
        (((L).iCycles Q.degree ((d) ξ)).val (fun i ↦ γ.lie (v i))) u₀) x :=
    (hc.trans (congrArg conj ht)).trans (starRingEnd_self_apply _)
  calc
    _ = (evStd) (hermitianCohomologySign Q.degree • χ) u₀ y := hvalues u₀ y
    _ = hermitianCohomologySign Q.degree • (evStd) χ u₀ y :=
      derivedHermitianExtEvaluation_zsmul_unit D hD hDfin S hS hSfin (r) hK hM
        γK hC γ hB (lC) hlC h₁C (l) hl h₁ (η) X (JX) Q.degree T
        (hermitianCohomologySign Q.degree) χ u₀ y
    _ = hermitianCohomologySign Q.degree • restrictedHermitianEvaluation X γ hB hM
        (tensorDualEval hB (Tr) (V)
          (((L).iCycles Q.degree ((d) ξ)).val (fun i ↦ γ.lie (v i))) u₀) x :=
      congrArg (hermitianCohomologySign Q.degree • ·) he
    _ = _ := congrArg (fun q ↦ hermitianCohomologySign Q.degree •
      restrictedHermitianEvaluation X γ hB hM (tensorDualEval hB (Tr) (V) q u₀) x)
        ((congrArg (fun q ↦ q.val (fun i ↦ γ.lie (v i))) hd).trans
          (compactRelativeDualityTerm_projection (H) (MPair) (HPair) hM hi hB hinc hder hH
            (Y) (trQ) S hS j₀ hj₀ hdeg ζ (fun i ↦ γ.lie (v i))))


section FixedMiddleComparison

variable [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

local instance fixedMiddleExt : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
  @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
    (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _

/-- The prescribed determinant-coordinate comparison on every finite compact Hom space. -/
def IsMiddleCompactComparison (E : (BK) ≅ (RK)) : Prop :=
  ∀ (V₀ : Representations.{u} (Q.compactLieAtLeviGroup hC))
    (U : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ U.V]
    (g : U ⟶ (BK).obj V₀), g ≫ E.hom.app V₀ =
      (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
        i₀ h₀ j₀ hj₀ U V₀ ε).hom g

local notation "MiddleCmp" => Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
  i₀ h₀ j₀ hj₀ ε

set_option maxHeartbeats 600000 in
/-- The determinant-coordinate action on finite compact Hom spaces uniquely
determines the natural middle comparison, independently of any compact type. -/
theorem bernsteinZuckermanMiddle_compactCoefficientNatIso_ext
    (E E' : (BK) ≅ (RK)) (hE : (MiddleCmp) E) (hE' : (MiddleCmp) E') : E = E' := by
  apply Iso.ext
  apply NatTrans.ext
  funext V₀
  apply hom_ext_of_finiteCompactTypes (P.compactLiePair_full hC)
  intro U _ g
  exact (hE V₀ U g).trans (hE' V₀ U g).symm

set_option maxHeartbeats 800000 in
/-- One unique middle comparison has the prescribed determinant normalization
simultaneously on all compact types and all coefficient modules. -/
theorem existsUnique_bernsteinZuckermanMiddle_compactCoefficientNatIso :
    ∃! E : (BK) ≅ (RK), (MiddleCmp) E := by
  obtain ⟨E, hE⟩ := Q.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ ε
  refine ⟨E, hE, ?_⟩
  intro E' hE'
  exact Q.bernsteinZuckermanMiddle_compactCoefficientNatIso_ext
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ ε E' E hE' hE

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option backward.defeqAttrib.useBackward true in
/-- The explicit finite-sum pairing holds for any comparison with the fixed
determinant characterization. The same comparison therefore works for every
compact type, without making a new normalization for each type. -/
theorem bernsteinZuckermanMiddle_standard_sum_pairing
    (E : (BK) ≅ (RK)) (hE : (MiddleCmp) E) :
    letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
    letI := rationalChainComodule (qco)
      (determinantCoefficientComodule (qco) (Y).coaction hB (Module.finrank ℂ (Wq))) Q.degree
      ∀ (bX : X ⟶ (V)) (f : T ⟶ (BK).obj X),
      ∃ (ξ : (K).cycles Q.degree) (ζ : Chains P.k (Yt).V Q.degree),
        (b).hom (f ≫ (BK).map bX) = (K).homologyπ Q.degree ξ ∧
        compactPairRelativeChainProjection (H) (MPair) (HPair) hM hi hB (Yt) Q.degree ζ =
          (untwist).inv.f Q.degree ((K).iCycles Q.degree ξ) ∧
        ∀ (u₀ : T.V) {α : Type*} (s : Finset α)
          (a₀ : α → CompactHecke.algebra D)
          (v : α → Fin Q.degree → P.k) (x : α → X.V)
          (z : ((StdC).cycles Q.degree).V),
          linearMap ((StdC).iCycles Q.degree) z =
            (StdHeckeSum) s a₀ v x →
          restrictedHermitianFunctorEvaluation ((BK).obj X) γK hC hK
              (linearMap ((formMap) E (δ) bX) (linearMap f u₀))
              (linearMap (StdA).inv (linearMap ((StdC).homologyπ Q.degree) z)) =
            hermitianCohomologySign Q.degree •
              ∑ i ∈ s, restrictedHermitianEvaluation X γ hB hM
                (tensorDualEval hB (Tr) (V)
                  (determinantChainContraction (Module.finrank ℂ (Wq)) Q.degree Q.degree
                    (CompactHecke.averageAtTrivial S hS j₀ (quotientChainMap (H).toSubmodule Q.degree ζ))
                    ((H).toSubmodule.mkQ ∘ (fun j ↦ γ.lie (v i j)))) ((StdArg) (a₀ i) u₀)) (x i) := by
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
  have comparison := Q.exists_bernsteinZuckermanMiddle_standard_sum_pairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ T γ X ε γK hLie hCoord
  let E' : (BK) ≅ (RK) := comparison.choose
  have hE' : (MiddleCmp) E' := comparison.choose_spec.1
  have heq : E' = E := Q.bernsteinZuckermanMiddle_compactCoefficientNatIso_ext
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ ε E' E hE' hE
  have hPair := comparison.choose_spec.2
  with_unfolding_all
    exact heq ▸ hPair

end FixedMiddleComparison

end ClassicalFPP.ProperThetaStableParabolic

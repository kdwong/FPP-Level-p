import ClassicalFPP.BernsteinZuckermanHermitianCocycles

noncomputable section

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.PairModule ClassicalFPP.PairHecke ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct ComplexConjugate BigOperators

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
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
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

local instance prescribedPairingInjectives : EnoughInjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC)) :=
  enoughInjectives hM

variable (T : PairModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (γ : PairConjugation (Q.compactLieAtLeviGroup hC))
  (X : PairModule.{u} (Q.compactLieAtLeviGroup hC)) (R : ProjectiveResolution X)
  (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)))
      (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC))) ≃ₗ[ℂ] ℂ)

local notation "Tr" => restrictCompact (r) T
local instance prescribedPairingRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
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

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every prescribed representative of the actual relative class gives the
same reciprocal Ext class of the actual induced pairing. Its projective
representative is the specified determinant contraction of that cycle. -/
theorem bernsteinZuckermanMiddle_induced_pairing_of_relative_cycle :
    letI : EnoughProjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin hM
    letI : HasExt.{u} (PairModule.{u} (Q.compactLieAtLeviGroup hC)) :=
      @hasExt_of_enoughInjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC)) _ _
        (inferInstanceAs (LocallySmall.{u} (PairModule.{u} (Q.compactLieAtLeviGroup hC)))) _
    letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
    ∀ (E : (BK) ≅ (RK)),
      (∀ (V₀ : PairModule.{u} (Q.compactLieAtLeviGroup hC))
        (U : PairModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ U.V]
        (g : U ⟶ (BK).obj V₀), g ≫ E.hom.app V₀ =
          (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
            i₀ h₀ j₀ hj₀ U V₀ ε).hom g) →
      ∀ (bX : X ⟶ (V)) (f : T ⟶ (BK).obj X) (ξ : (K).cycles Q.degree),
      (b).hom (f ≫ (BK).map bX) = (K).homologyπ Q.degree ξ →
      ∃ θ : (M).cycles Q.degree,
        (p).hom ((e).hom (f ≫ (BK).map bX)) = (M).homologyπ Q.degree θ ∧
        (M).iCycles Q.degree θ = (t).inv.f Q.degree ((L).iCycles Q.degree ((d) ξ)) ∧
        (rec) (f ≫ (formMap) E (δ) bX) = hermitianExtTransposeEquiv γ hB hM (l) hl h₁ X (Tr) R Q.degree
          ((projectiveHomologyIsoExt (R := ℂ) (JT) (V) Q.degree).hom ((M).homologyπ Q.degree θ)) := by
  letI : EnoughProjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  letI : HasExt.{u} (PairModule.{u} (Q.compactLieAtLeviGroup hC)) :=
    @hasExt_of_enoughInjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC)) _ _
      (inferInstanceAs (LocallySmall.{u} (PairModule.{u} (Q.compactLieAtLeviGroup hC)))) _
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
  intro E hE bX f ξ hξ
  obtain ⟨ξ₀, θ₀, _, hθ₀, _, hr⟩ := Q.exists_bernsteinZuckermanMiddle_induced_pairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ T γ X R ε γK hLie hCoord E hE bX f
  obtain ⟨θ, hθ, ht⟩ := Q.exists_bernsteinZuckermanMiddle_projective_cycle_of_relative_cycle
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ T (V) (I) ε
      (f ≫ (BK).map bX) ξ hξ
  refine ⟨θ, hθ, ht, hr.trans ?_⟩
  apply congrArg (hermitianExtTransposeEquiv γ hB hM (l) hl h₁ X (Tr) R Q.degree)
  exact congrArg (projectiveHomologyIsoExt (R := ℂ) (JT) (V) Q.degree).hom
    (hθ₀.symm.trans hθ)

local notation "TX" => tensorRight (finiteDualModule hB (Tr)) hB
local notation "Ksrc" => compactPairRelativeChainComplex (H) (MPair) (HPair) hM hi hB
  (Functor.obj (TX) X)
local notation "bsrc" => bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin (r)
  hK hM hC hB T (P.compactLiePair_full hC) i₀ h₀ (H) (HPair) hi hinc hder hH
  (l) hl h₁ X (ProjectiveResolution.of X) Q.degree

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient morphism may be applied to any prescribed relative cycle
before determinant duality. This gives the actual reciprocal pairing class,
without choosing an unrelated representative in the Hermitian-dual coefficient. -/
theorem bernsteinZuckermanMiddle_induced_pairing_of_coefficient_cycle :
    letI : EnoughProjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin hM
    letI : HasExt.{u} (PairModule.{u} (Q.compactLieAtLeviGroup hC)) :=
      @hasExt_of_enoughInjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC)) _ _
        (inferInstanceAs (LocallySmall.{u} (PairModule.{u} (Q.compactLieAtLeviGroup hC)))) _
    letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
    ∀ (E : (BK) ≅ (RK)),
      (∀ (V₀ : PairModule.{u} (Q.compactLieAtLeviGroup hC))
        (U : PairModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ U.V]
        (g : U ⟶ (BK).obj V₀), g ≫ E.hom.app V₀ =
          (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
            i₀ h₀ j₀ hj₀ U V₀ ε).hom g) →
      ∀ (bX : X ⟶ (V)) (f : T ⟶ (BK).obj X) (ξ : (Ksrc).cycles Q.degree),
      (bsrc).hom f = (Ksrc).homologyπ Q.degree ξ →
      ∃ θ : (M).cycles Q.degree,
        (p).hom ((e).hom (f ≫ (BK).map bX)) = (M).homologyπ Q.degree θ ∧
        (M).iCycles Q.degree θ = (t).inv.f Q.degree ((L).iCycles Q.degree ((d) (HomologicalComplex.cyclesMap
          (compactPairRelativeCoefficientChainMap (H) (MPair) (HPair) hM hi hB
            ((TX).map bX)) Q.degree ξ))) ∧
        (rec) (f ≫ (formMap) E (δ) bX) = hermitianExtTransposeEquiv γ hB hM (l) hl h₁ X (Tr) R Q.degree
          ((projectiveHomologyIsoExt (R := ℂ) (JT) (V) Q.degree).hom ((M).homologyπ Q.degree θ)) := by
  letI : EnoughProjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  letI : HasExt.{u} (PairModule.{u} (Q.compactLieAtLeviGroup hC)) :=
    @hasExt_of_enoughInjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC)) _ _
      (inferInstanceAs (LocallySmall.{u} (PairModule.{u} (Q.compactLieAtLeviGroup hC)))) _
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
  intro E hE bX f ξ hξ
  let c := compactPairRelativeCoefficientChainMap (H) (MPair) (HPair) hM hi hB ((TX).map bX)
  let J₀ := ProjectiveResolution.of X
  let J₁ := ProjectiveResolution.of (V)
  let φ : ProjectiveResolution.Hom J₀ J₁ bX :=
    ⟨ProjectiveResolution.lift bX J₀ J₁, ProjectiveResolution.lift_commutes_zero bX J₀ J₁⟩
  have hn := bernsteinCompactHomIsoRelativeHomology_naturality
    D hD hDfin S hS hSfin (r) hK hM hC hB T (P.compactLiePair_full hC)
    i₀ h₀ (H) (HPair) hi hinc hder hH (l) hl h₁ bX J₀ J₁ φ Q.degree
  have he := congrArg (fun a ↦ a f) hn
  change (b).hom (f ≫ (BK).map bX) =
    HomologicalComplex.homologyMap c Q.degree ((bsrc).hom f) at he
  have hc := congrArg (fun a ↦ a ξ) (HomologicalComplex.homologyπ_naturality c Q.degree)
  have hclass : (b).hom (f ≫ (BK).map bX) =
      (K).homologyπ Q.degree (HomologicalComplex.cyclesMap c Q.degree ξ) :=
    (he.trans (congrArg (HomologicalComplex.homologyMap c Q.degree) hξ)).trans hc
  exact Q.bernsteinZuckermanMiddle_induced_pairing_of_relative_cycle
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ T γ X R ε γK hLie hCoord
      E hE bX f (HomologicalComplex.cyclesMap c Q.degree ξ) hclass

local notation "JX" => relativePairProjectiveResolutionArbitrary
  (H) (MPair) (HPair) hM hi hB hinc hder hH X (l) hl h₁
local notation "MXrel" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (JX))
  ℂ (Functor.obj (HD) (op (Tr)))
local notation "τrel" => relativeTensorHermitianCochainIso
  (H) (MPair) (HPair) hM hi hB hinc hder hH γ (Tr) X
local notation "Zdeg" => relativeExteriorPairModule (H) (MPair) (HPair) hM hi hB hinc hder Q.degree

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- A prescribed inducing-coefficient cycle gives the exact standard relative
transpose of the actual pairing, including the proved degree unit and every
exterior-generator evaluation. No positivity or finite coefficient is assumed. -/
theorem bernsteinZuckermanMiddle_relative_ext_pairing_of_coefficient_cycle :
    letI : EnoughProjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin hM
    letI : HasExt.{u} (PairModule.{u} (Q.compactLieAtLeviGroup hC)) :=
      @hasExt_of_enoughInjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC)) _ _
        (inferInstanceAs (LocallySmall.{u} (PairModule.{u} (Q.compactLieAtLeviGroup hC)))) _
    letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
    ∀ (E : (BK) ≅ (RK)),
      (∀ (V₀ : PairModule.{u} (Q.compactLieAtLeviGroup hC))
        (U : PairModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ U.V]
        (g : U ⟶ (BK).obj V₀), g ≫ E.hom.app V₀ =
          (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
            i₀ h₀ j₀ hj₀ U V₀ ε).hom g) →
      ∀ (bX : X ⟶ (V)) (f : T ⟶ (BK).obj X) (ξ : (Ksrc).cycles Q.degree),
      (bsrc).hom f = (Ksrc).homologyπ Q.degree ξ →
      ∃ (θ : (M).cycles Q.degree) (ψ : (MXrel).cycles Q.degree),
        (p).hom ((e).hom (f ≫ (BK).map bX)) = (M).homologyπ Q.degree θ ∧
        (M).iCycles Q.degree θ = (t).inv.f Q.degree ((L).iCycles Q.degree ((d) (HomologicalComplex.cyclesMap
          (compactPairRelativeCoefficientChainMap (H) (MPair) (HPair) hM hi hB
            ((TX).map bX)) Q.degree ξ))) ∧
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
                (((L).iCycles Q.degree ((d) (HomologicalComplex.cyclesMap
          (compactPairRelativeCoefficientChainMap (H) (MPair) (HPair) hM hi hB
            ((TX).map bX)) Q.degree ξ))).val (fun i ↦ γ.lie (v i))) t₀) x)) ∧
        ∀ (u₀ : T.V) (y : ((BK).obj X).V),
          restrictedHermitianFunctorEvaluation ((BK).obj X) γK hC hK
              (linearMap ((formMap) E (δ) bX) (linearMap f u₀)) y =
            (evExt) (hermitianCohomologySign Q.degree •
              (projectiveHomologyIsoExt (R := ℂ) (JX) ((HD).obj (op (Tr))) Q.degree).hom
                ((MXrel).homologyπ Q.degree ψ)) u₀ y := by
  letI : EnoughProjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  letI : HasExt.{u} (PairModule.{u} (Q.compactLieAtLeviGroup hC)) :=
    @hasExt_of_enoughInjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC)) _ _
      (inferInstanceAs (LocallySmall.{u} (PairModule.{u} (Q.compactLieAtLeviGroup hC)))) _
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
  intro E hE bX f ξ hξ
  let ξd := (HomologicalComplex.cyclesMap
          (compactPairRelativeCoefficientChainMap (H) (MPair) (HPair) hM hi hB
            ((TX).map bX)) Q.degree ξ)
  obtain ⟨θ, hθ, hdet, hr⟩ := Q.bernsteinZuckermanMiddle_induced_pairing_of_coefficient_cycle
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ T γ X R ε γK hLie hCoord
      E hE bX f ξ hξ
  obtain ⟨ψ, hψ, hExt⟩ := exists_hermitianExtTranspose_relative_complex_cocycle
    (H) (MPair) (HPair) hM hi hB hinc hder hH hBred γ (l) hl h₁ (Tr) X R Q.degree θ
  have hrec := hr.trans hExt
  refine ⟨θ, ψ, hθ, hdet, hψ, hrec, ?_, ?_⟩
  · intro v x t₀
    let w := compactLieInducedGenerator (H) (Zdeg).action
      (exteriorPower.ιMulti ℂ Q.degree (fun i ↦ (H).toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] x
    have he := congrArg (fun a ↦ restrictedHermitianEvaluation (Tr) γ hB hM (linearMap a w) t₀) hψ
    have hf := congrArg (fun a ↦ restrictedHermitianEvaluation (Tr) γ hB hM
      (linearMap ((τrel).hom.f Q.degree a) w) t₀) hdet
    exact he.trans (hf.trans (relativeHermitianTranspose_tensor_inv_eval
      (H) (MPair) (HPair) hM hi hB hinc hder hH hBred γ (Tr) X Q.degree
      ((L).iCycles Q.degree ((d) ξd)) v x t₀))
  · intro u₀ y
    have he := congrArg (fun a ↦ (evExt) a u₀ y) hrec
    unfold derivedHermitianExtEvaluation at he
    rw [AddEquiv.symm_apply_apply] at he
    convert he using 1 <;> rfl

end ClassicalFPP.ProperThetaStableParabolic

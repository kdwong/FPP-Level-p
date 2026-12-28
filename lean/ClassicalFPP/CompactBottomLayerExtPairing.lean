import ClassicalFPP.CompactBottomLayerCocyclePairing
import ClassicalFPP.BernsteinZuckermanPrescribedPairing

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct ComplexConjugate BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor zuckermanFunctor
  bernsteinCompactHomIsoRelativeHomology zuckermanCompactHomIsoProjective
  relativePairTensorCochainIso compactLeviUntwistedDualityCyclesMap
  projectiveHomologyIsoExt injectiveHomologyIsoExt hermitianExtTransposeEquiv
  restrictedHermitianDual_injectiveResolution zuckermanDerivedHomIso
  hermitianInductionComparison completedRestrictionDualIso derivedHermitianComparisonNatIso
  derivedHermitianExtHomEquiv bernsteinDerivedFormMap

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
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (hreal : P.AdjointDefinedOverReal)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  (HA : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
    (Q.ambientPairConjugation hreal))

local notation "MP" => Q.compactLieAtLeviGroup hC
local notation "HP" => Q.compactLeviTangentPair hC hB
local notation "H" => Q.compactLeviTangent hC
local notation "N" => Q.compactOppositeNilradical
local notation "r" => Q.compactLiePairRestriction hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hH" => Q.compactLeviTangentPair_full hC hB
local notation "hCred" => CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC
local notation "ℓ" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hℓ" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "hℓ₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀
local notation "ℓC" => CompactHecke.localUnit D hD (Singleton.singleton i₀)
local notation "hℓC" => CompactHecke.integralAtTrivial_left D hD i₀ h₀
local notation "hℓC₁" => CompactHecke.integralAtTrivial_one D hD i₀ h₀
local notation "γ" => Q.compactLieAtLeviGroupConjugation hC hreal
local notation "γK" => P.compactLiePairConjugation hC hreal
local notation "Tr" => restrictCompact (r) T

local instance extPairingRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance extPairingInjectives : EnoughInjectives (Representations.{u} (MP)) := enoughInjectives (hM)
variable [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]
local instance extPairingHasExt : HasExt.{u} (Representations.{u} (MP)) :=
  @hasExt_of_enoughInjectives (Representations.{u} (MP)) _ _
    (inferInstanceAs (LocallySmall.{u} (Representations.{u} (MP)))) _

local notation "TD" => finiteDualModule hB (Tr)
local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation "A" => Q.compactOppositeNilradicalChainComplex hC hB (CY)
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "HU" => Q.oppositeInducedCompactHermitianForm hC Z hreal HA
local notation "HD" => restrictedHermitianDualFunctor (γ) hB (hM)
local notation "V" => Functor.obj (HD) (op (UM))
local notation "bH" => InvariantHermitianForm.toDualMorphism (HU) hB (hM)
local notation "TX" => tensorRight (TD) hB
local notation "YH" => Functor.obj (TX) (V)
local notation "KH" => compactPairRelativeChainComplex (H) (MP) (HP) (hM) (hi) hB (YH)
local notation "L" => relativePairCochainComplex (H) (MP) (HP) (hM) (hi) hB (hinc) (hder) (YH) (hH)
local notation "ε" => Q.compactLeviOppositeDualDeterminant hC hB φ
local notation "dH" => Q.compactLeviUntwistedDualityCyclesMap hC hB S hS j₀ hj₀ (YH) (ε)
local notation "FU" => Q.compactBottomLayerNilradicalChainMap hC hB T Z (ℓ) (hℓ) (hℓ₁)
local notation "cH" => compactPairRelativeCoefficientChainMap (H) (MP) (HP) (hM) (hi) hB
  (CategoryTheory.Functor.map (TX) (bH))
local notation "gZ" => Q.compactBottomLayerGeneratorComoduleHom hC hB Z
local notation "bU" => Q.compactBottomLayer_compactHomIsoNilradicalHomology hC hB
  D hD hDfin S hS hSfin i₀ h₀ T (ℓ) (hℓ) (hℓ₁) Z Q.degree
local notation "BK" => bernsteinDerived D hD hDfin S hS hSfin (r) (hK) (hM) Q.degree
local notation "RK" => zuckermanDerived (hK) (hM) Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "η" => hermitianInductionComparison (r) (hK) (hM) (γK) hC (γ) hB
  (fun _ ↦ rfl) (fun c ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal c))
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin (r) (hK) (hM))
  (completedRestrictionDualIso D hD hDfin S hS hSfin (r) (hK) (hM) hC hB)
local notation "δ" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin (r) (hK) (hM)
  (γK) hC (γ) hB (ℓC) (hℓC) (hℓC₁) (ℓ) (hℓ) (hℓ₁) (η) Q.degree
local notation "formMap" => bernsteinDerivedFormMap D hD hDfin S hS hSfin (r) (hK) (hM) (γK) hC (γ) hB
local notation "JX" => relativePairProjectiveResolutionArbitrary
  (H) (MP) (HP) (hM) (hi) hB (hinc) (hder) (hH) (UM) (ℓ) (hℓ) (hℓ₁)
local notation "rec" => derivedHermitianExtHomEquiv D hD hDfin S hS hSfin (r) (hK) (hM)
  (γK) hC (γ) hB (ℓC) (hℓC) (hℓC₁) (ℓ) (hℓ) (hℓ₁) (η) (UM) (JX) Q.degree T
local notation "evExt" => derivedHermitianExtEvaluation D hD hDfin S hS hSfin (r) (hK) (hM)
  (γK) hC (γ) hB (ℓC) (hℓC) (hℓC₁) (ℓ) (hℓ) (hℓ₁) (η) (UM) (JX) Q.degree T
local notation "MX" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (JX))
  ℂ (Functor.obj (HD) (op (Tr)))
local notation "Zdeg" => relativeExteriorGKModule (H) (MP) (HP) (hM) (hi) hB (hinc) (hder) Q.degree
local notation "MiddleCmp" => Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
  i₀ h₀ j₀ hj₀ (ε)

/-- The actual reciprocal Ext class and its Levi-generator evaluations,
with the actual induced pairing and the established degree sign retained. -/
def HasNormalizedBottomLayerExtPairing (E : (BK) ≅ (RK)) : Prop :=
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) (hCred) T
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  ∀ (f : T ⟶ (BK).obj (UM)) (ξ : (A).cycles Q.degree),
    (bU).hom f = (A).homologyπ Q.degree ξ →
    ∀ {α : Type u} (s : Finset α) (w : α → ⋀[ℂ]^Q.degree (N))
      (z : α → Z.V) (t₀ : α → (TD).V),
      (A).iCycles Q.degree ξ = ∑ a ∈ s,
        compactAbsoluteChainProjection (cN) (CY).coaction Q.degree
          (w a ⊗ₜ[ℂ] (z a ⊗ₜ[ℂ] t₀ a)) →
      ∃ ψ : (MX).cycles Q.degree,
        (rec) (f ≫ (formMap) E (δ) (bH)) = hermitianCohomologySign Q.degree •
          (projectiveHomologyIsoExt (R := ℂ) (JX) ((HD).obj (op (Tr))) Q.degree).hom
            ((MX).homologyπ Q.degree ψ) ∧
        (∀ (y : Fin Q.degree → N) (v : Z.V) (t : T.V),
          restrictedHermitianEvaluation (Tr) (γ) hB (hM)
            (linearMap ((MX).iCycles Q.degree ψ)
              (compactLieInducedGenerator (H) (Zdeg).action
                (exteriorPower.ιMulti ℂ Q.degree
                  (fun i ↦ (H).toSubmodule.mkQ ((y i).val.val : P.k))) ⊗ₜ[ℂ] (gZ) v)) t =
            conj (Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ
              (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] v) t
              (CompactHecke.averageAtTrivial («V» := Chains (N) (CY).V Q.degree) S hS j₀
                (∑ a ∈ s, w a ⊗ₜ[ℂ] (z a ⊗ₜ[ℂ] t₀ a))))) ∧
        ∀ (u₀ : T.V) (y : ((BK).obj (UM)).V),
          restrictedHermitianFunctorEvaluation ((BK).obj (UM)) (γK) hC (hK)
              (linearMap ((formMap) E (δ) (bH)) (linearMap f u₀)) y =
            (evExt) (hermitianCohomologySign Q.degree •
              (projectiveHomologyIsoExt (R := ℂ) (JX) ((HD).obj (op (Tr))) Q.degree).hom
                ((MX).homologyπ Q.degree ψ)) u₀ y

set_option allowUnsafeReducibility true in
attribute [local irreducible] relativePairProjectiveResolutionArbitrary

/-- The normalized actual complementary cocycle computes the reciprocal Ext
representative of the original bottom-layer class, without replacing that class. -/
theorem hasNormalizedBottomLayerExtPairing_of_cocycle
    (E : (BK) ≅ (RK)) (hE : (MiddleCmp) E)
    (hnorm : Q.HasNormalizedBottomLayerCocyclePairing hC hB Z T S hS j₀ hj₀ hreal φ bZ HA) :
    Q.HasNormalizedBottomLayerExtPairing D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
      Z T hreal φ bZ HA E := by
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) (hCred) T
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  intro f ξ hclass α s w z t₀ hξ
  have hrelative := Q.compactBottomLayerNilradicalChainMap_apply_cycle hC hB T Z
    (ℓ) (hℓ) (hℓ₁) D hD hDfin S hS hSfin i₀ h₀ Q.degree f ξ hclass
  have prescribed :=
    Q.bernsteinZuckermanMiddle_relative_ext_pairing_of_coefficient_cycle
      D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ T (γ) (UM) (JX) (ε) (γK)
      (fun _ ↦ rfl) (fun c ↦ (Q.compactLeviCoordinateConjugation_apply hreal c).symm)
  have fixed := prescribed E hE
  let b : (UM) ⟶ (V) := bH
  have coefficient := fixed b
  have vector := coefficient f
  have cycle := vector (HomologicalComplex.cyclesMap (FU) Q.degree ξ)
  let data := cycle hrelative
  let ψ := data.choose_spec.choose
  have hrec := data.choose_spec.choose_spec.2.2.2.1
  have hgen := data.choose_spec.choose_spec.2.2.2.2.1
  have heval := data.choose_spec.choose_spec.2.2.2.2.2
  refine ⟨ψ, hrec, ?_, heval⟩
  intro y v t
  have hv := hgen (fun i ↦ ((y i).val.val : P.k)) ((gZ) v) t
  have hc := hnorm s w z t₀ ξ hξ y v t
  have hmap : HomologicalComplex.cyclesMap (cH) Q.degree
      (HomologicalComplex.cyclesMap (FU) Q.degree ξ) =
      HomologicalComplex.cyclesMap ((FU) ≫ (cH)) Q.degree ξ :=
    (congrArg (fun a ↦ a ξ) (HomologicalComplex.cyclesMap_comp (FU) (cH) Q.degree)).symm
  have hc₀ := congrArg (fun a : (KH).cycles Q.degree ↦
    Q.compactBottomLayerHermitianTensorEvaluation hC hB Z T hreal v t
      (((L).iCycles Q.degree ((dH) a)).val
        (fun i ↦ (γ).lie ((y i).val.val : P.k)))) hmap
  exact hv.trans (congrArg conj (hc₀.trans hc))

/-- One opposite-induced form and the prescribed comparison give the actual
reciprocal Ext pairing simultaneously for all finite compact types. -/
theorem exists_normalizedBottomLayerExtPairing :
    ∃ HA₀ : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
        (Q.ambientPairConjugation hreal),
      ∀ φ₀ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ,
        ∃ E : (BK) ≅ (RK),
          Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
            (Q.compactLeviOppositeDualDeterminant hC hB φ₀) E ∧
          ∀ (T₀ : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T₀.V],
            Q.HasNormalizedBottomLayerExtPairing D hD hDfin S hS hSfin hC hB
              i₀ h₀ j₀ hj₀ Z T₀ hreal φ₀ bZ HA₀ E := by
  obtain ⟨HA₀, hnorm⟩ := Q.exists_normalizedBottomLayerCocyclePairing
    hC hB Z S hS j₀ hj₀ hreal bZ
  refine ⟨HA₀, ?_⟩
  intro φ₀
  obtain ⟨E, hE, _⟩ := Q.existsUnique_bernsteinZuckermanMiddle_compactCoefficientNatIso
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
      (Q.compactLeviOppositeDualDeterminant hC hB φ₀)
  refine ⟨E, hE, ?_⟩
  intro T₀ _
  exact Q.hasNormalizedBottomLayerExtPairing_of_cocycle D hD hDfin S hS hSfin hC hB
    i₀ h₀ j₀ hj₀ Z T₀ hreal φ₀ bZ HA₀ E hE (hnorm T₀ φ₀)


set_option allowUnsafeReducibility true in
attribute [local semireducible] bernsteinFunctor relativePairProjectiveResolutionArbitrary

local notation "StdC" => Functor.obj (Functor.mapHomologicalComplex
  (bernsteinFunctor D hD hDfin S hS hSfin (r) (hK) (hM)) (ComplexShape.down ℕ))
  (ProjectiveResolution.complex (JX))
local notation "StdA" => bernsteinDerived_isoResolution D hD hDfin S hS hSfin
  (r) (hK) (hM) (UM) (JX) Q.degree

private def bottomLayerHermitianCompactArgument (a : CompactHecke.algebra D) (t : T.V) : T.V :=
  (ConjugateSpace.of T.V).symm
    (LinearMap.tensorComponent (CompactHecke.convolutionAntipode
      (a : WithConv ((ℂ ⊗[ℝ] A₀) →ₗ[ℂ] ℂ))).ofConv
      (((conjugateFunctor (γK) hC).obj T).coact (ConjugateSpace.of T.V t)))

local notation "Arg" => bottomLayerHermitianCompactArgument
  (D := D) (hC := hC) (T := T) (hreal := hreal)

private def bottomLayerStandardHeckeGenerator (a : CompactHecke.algebra D)
    (y : Fin Q.degree → N) (v : Z.V) : ((StdC).X Q.degree).V :=
  bernsteinTmul D hD hDfin S hS hSfin (r) (hK) (hM) ((JX).complex.X Q.degree)
    (PairHecke.compactInclusion D hD hDfin (P.compactLiePair hC) (hK) a)
    (compactLieInducedGenerator (H) (Zdeg).action
      (exteriorPower.ιMulti ℂ Q.degree
        (fun i ↦ (H).toSubmodule.mkQ ((y i).val.val : P.k))) ⊗ₜ[ℂ] (gZ) v)

local notation "StdGen" => bottomLayerStandardHeckeGenerator
  Q D hD hDfin S hS hSfin hC hB j₀ hj₀ Z

/-- The actual induced pairing on a complete finite standard bottom-layer
cycle is the normalized averaged Levi pairing, with the same degree unit. -/
theorem normalizedBottomLayerExtPairing_standard_sum (E : (BK) ≅ (RK))
    (hpair : Q.HasNormalizedBottomLayerExtPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E) :
    letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) (hCred) T
    letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
      rationalChainComodule (cN) (CY).coaction Q.degree
    ∀ (f : T ⟶ (BK).obj (UM)) (ξ : (A).cycles Q.degree),
      (bU).hom f = (A).homologyπ Q.degree ξ →
      ∀ {α β : Type u} (s : Finset α) (w : α → ⋀[ℂ]^Q.degree (N))
        (v : α → Z.V) (t₀ : α → (TD).V),
        (A).iCycles Q.degree ξ = ∑ a ∈ s,
          compactAbsoluteChainProjection (cN) (CY).coaction Q.degree
            (w a ⊗ₜ[ℂ] (v a ⊗ₜ[ℂ] t₀ a)) →
        ∀ (t : T.V) (s' : Finset β) (a : β → CompactHecke.algebra D)
          (y : β → Fin Q.degree → N) (z : β → Z.V)
          (ξ' : ((StdC).cycles Q.degree).V),
          linearMap ((StdC).iCycles Q.degree) ξ' = ∑ b ∈ s', (StdGen) (a b) (y b) (z b) →
          restrictedHermitianFunctorEvaluation ((BK).obj (UM)) (γK) hC (hK)
              (linearMap ((formMap) E (δ) (bH)) (linearMap f t))
              (linearMap (StdA).inv (linearMap ((StdC).homologyπ Q.degree) ξ')) =
            hermitianCohomologySign Q.degree • ∑ b ∈ s',
              Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ
                (exteriorPower.ιMulti ℂ Q.degree (y b) ⊗ₜ[ℂ] z b) ((Arg) (a b) t)
                (CompactHecke.averageAtTrivial («V» := Chains (N) (CY).V Q.degree) S hS j₀
                  (∑ a ∈ s, w a ⊗ₜ[ℂ] (v a ⊗ₜ[ℂ] t₀ a))) := by
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) (hCred) T
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  intro f ξ hclass α β s w v t₀ hξ t s' a y z ξ' hξ'
  let data := hpair f ξ hclass s w v t₀ hξ
  let ψ := data.choose
  have hgen := data.choose_spec.2.1
  have heval := data.choose_spec.2.2
  let χ := (projectiveHomologyIsoExt (R := ℂ) (JX) ((HD).obj (op (Tr))) Q.degree).hom
    ((MX).homologyπ Q.degree ψ)
  let test := linearMap (StdA).inv (linearMap ((StdC).homologyπ Q.degree) ξ')
  let x := fun b ↦ compactLieInducedGenerator (H) (Zdeg).action
    (exteriorPower.ιMulti ℂ Q.degree
      (fun i ↦ (H).toSubmodule.mkQ ((y b i).val.val : P.k))) ⊗ₜ[ℂ] (gZ) (z b)
  have hc := derivedHermitianExtEvaluation_sum_compact_generators
    D hD hDfin S hS hSfin (r) (hK) (hM) (γK) hC (γ) hB (ℓC) (hℓC) (hℓC₁)
    (ℓ) (hℓ) (hℓ₁) (fun _ ↦ rfl)
    (fun c ↦ (Q.compactLeviCoordinateConjugation_apply hreal c).symm)
    (UM) (JX) Q.degree T ψ t s' a x ξ' (by with_unfolding_all exact hξ')
  have hs : (evExt) χ t test = ∑ b ∈ s',
      Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ
        (exteriorPower.ιMulti ℂ Q.degree (y b) ⊗ₜ[ℂ] z b) ((Arg) (a b) t)
        (CompactHecke.averageAtTrivial («V» := Chains (N) (CY).V Q.degree) S hS j₀
          (∑ a ∈ s, w a ⊗ₜ[ℂ] (v a ⊗ₜ[ℂ] t₀ a))) := by
    apply hc.trans
    apply Finset.sum_congr rfl
    intro b hb
    exact (congrArg conj (hgen (y b) (z b) ((Arg) (a b) t))).trans (starRingEnd_self_apply _)
  exact (heval t test).trans ((derivedHermitianExtEvaluation_zsmul_unit
    D hD hDfin S hS hSfin (r) (hK) (hM) (γK) hC (γ) hB
    (ℓC) (hℓC) (hℓC₁) (ℓ) (hℓ) (hℓ₁) (η) (UM) (JX) Q.degree T
    (hermitianCohomologySign Q.degree) χ t test).trans
      (congrArg (fun q ↦ hermitianCohomologySign Q.degree • q) hs))


end ClassicalFPP.ProperThetaStableParabolic

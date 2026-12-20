import ClassicalFPP.CompactBottomLayerCocyclePairing
import ClassicalFPP.CompactBottomLayerStandardCycles
import ClassicalFPP.DerivedHermitianExtFiniteEvaluation
import ClassicalFPP.BernsteinZuckermanPrescribedPairing

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.PairModule ClassicalFPP.PairHecke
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
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : PairModule.{u} Q.leviPair)
  (T : PairModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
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

local instance incomingPairingRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance incomingPairingInjectives : EnoughInjectives (PairModule.{u} (MP)) := enoughInjectives (hM)
variable [EnoughProjectives (PairModule.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC))]
local instance incomingPairingHasExt : HasExt.{u} (PairModule.{u} (MP)) :=
  @hasExt_of_enoughInjectives (PairModule.{u} (MP)) _ _
    (inferInstanceAs (LocallySmall.{u} (PairModule.{u} (MP)))) _

local notation "TD" => finiteDualModule hB (Tr)
local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation "A" => Q.compactOppositeNilradicalChainComplex hC hB (CY)
local notation "UM" => StableSubmodule.asPairModule (Q.oppositeInducedCompactSubmodule hC Z)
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
local notation "Zdeg" => relativeExteriorPairModule (H) (MP) (HP) (hM) (hi) hB (hinc) (hder) Q.degree
local notation "MiddleCmp" => Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
  i₀ h₀ j₀ hj₀ (ε)

set_option allowUnsafeReducibility true in
attribute [local irreducible] inverseHermitianExtCocycleTest inverseHermitianExtCocycleCoefficient

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

local notation "HK" => restrictedHermitianDualFunctor (γK) hC (hK)
local notation "DT" => Functor.obj (HK) (op T)
local notation "IH" => restrictedHermitianDual_injectiveResolution (γ) hB (hM)
  (ℓ) (hℓ) (hℓ₁) (UM) (JX)
local notation "Γ" => zuckermanFunctor (Q := (MP)) (hK) Q.restriction.toCoalgHom.toLinearMap
local notation "IC" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ))
  (InjectiveResolution.cocomplex (IH))
local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin (r) (hK) (hM)
local notation "StdC" => Functor.obj (Functor.mapHomologicalComplex (Ind) (ComplexShape.down ℕ))
  (ProjectiveResolution.complex (JX))
local notation "StdA" => bernsteinDerived_isoResolution
  D hD hDfin S hS hSfin (r) (hK) (hM) (UM) (JX) Q.degree
local notation "χ" ψ => Iso.hom (projectiveHomologyIsoExt (R := ℂ) (JX)
  (Functor.obj (HD) (op (Tr))) Q.degree) (HomologicalComplex.homologyπ (MX) Q.degree ψ)
local notation "Coeff" β => inverseHermitianExtCocycleCoefficient
  D hD hDfin S hS hSfin (r) (hK) (hM) (γK) hC (γ) hB
  (ℓ) (hℓ) (hℓ₁) (fun _ ↦ rfl)
  (fun c ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal c))
  (UM) (JX) Q.degree T β
local notation "dT" => restrictCompactFiniteDualIso (r) hC hB T

/-- The original standard coefficient before compact Bernstein induction. -/
def compactBottomLayerIncomingCoefficient (w : ⋀[ℂ]^Q.degree (N)) (z : Z.V) :
    ((JX).complex.X Q.degree).V :=
  compactLieInducedGenerator (H) (Zdeg).action
    (exteriorPower.map Q.degree (LieSubalgebra.toSubmodule (H)).mkQ
      (exteriorPower.map Q.degree
        (LieSubalgebra.incl (Q.oppositeParabolic.comap P.k.incl)).toLinearMap
        (exteriorPower.map Q.degree (LieSubalgebra.incl (N)).toLinearMap w))) ⊗ₜ[ℂ] (gZ) z

local notation "Gen" => compactBottomLayerIncomingCoefficient
  Q S hS hC hB j₀ hj₀ Z

/-- The actual normalized induced pairing on two prescribed bottom-layer
cycles has the original complete full-compact average. Its coefficient
functional is the actual reciprocal Ext cocycle with its normalized Levi
generator values. One fixed comparison and degree unit are retained. -/
def HasNormalizedBottomLayerIncomingPairing (E : (BK) ≅ (RK)) : Prop :=
    letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) (hCred) T
    letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
      rationalChainComodule (cN) (CY).coaction Q.degree
    letI := (tensorProduct (DT) (finiteDualModule hC T) hC).coaction
    ∀ (f : T ⟶ (BK).obj (UM)) (ξ : (A).cycles Q.degree),
      (bU).hom f = (A).homologyπ Q.degree ξ →
      ∀ {α : Type u} (s : Finset α) (w : α → ⋀[ℂ]^Q.degree (N))
        (z : α → Z.V) (t₀ : α → (TD).V),
      (A).iCycles Q.degree ξ = ∑ i ∈ s,
        compactAbsoluteChainProjection (cN) (CY).coaction Q.degree
          (w i ⊗ₜ[ℂ] (z i ⊗ₜ[ℂ] t₀ i)) →
      ∃ (ψ : (MX).cycles Q.degree) (β : T ⟶ (IC).cycles Q.degree),
        (rec) (f ≫ (formMap) E (δ) (bH)) =
          hermitianCohomologySign Q.degree • (χ ψ) ∧
        (∀ (x : ((JX).complex.X Q.degree).V) (t : T.V),
          restrictedHermitianEvaluation T (γK) hC (hK)
              (linearMap (Coeff β) x) t =
            restrictedHermitianEvaluation (Tr) (γ) hB (hM)
              (linearMap ((MX).iCycles Q.degree ψ) x) t) ∧
        (∀ (y : Fin Q.degree → N) (v : Z.V) (t : T.V),
          restrictedHermitianEvaluation (Tr) (γ) hB (hM)
            (linearMap ((MX).iCycles Q.degree ψ)
              (compactLieInducedGenerator (H) (Zdeg).action
                (exteriorPower.ιMulti ℂ Q.degree
                  (fun i ↦ (H).toSubmodule.mkQ ((y i).val.val : P.k))) ⊗ₜ[ℂ] (gZ) v)) t =
            conj (Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ
              (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] v) t
              (CompactHecke.averageAtTrivial S hS j₀
                (∑ i ∈ s, w i ⊗ₜ[ℂ] (z i ⊗ₜ[ℂ] t₀ i))))) ∧
        ∀ (g : T ⟶ (BK).obj (UM)) (ξ' : (A).cycles Q.degree),
          (bU).hom g = (A).homologyπ Q.degree ξ' →
          ∀ {α' : Type u} (s' : Finset α') (w' : α' → ⋀[ℂ]^Q.degree (N))
            (z' : α' → Z.V) (t' : α' → (TD).V),
          (A).iCycles Q.degree ξ' = ∑ i ∈ s',
            compactAbsoluteChainProjection (cN) (CY).coaction Q.degree
              (w' i ⊗ₜ[ℂ] (z' i ⊗ₜ[ℂ] t' i)) →
          ∀ (u₀ v₀ : T.V),
          restrictedHermitianFunctorEvaluation ((BK).obj (UM)) (γK) hC (hK)
              (linearMap ((formMap) E (δ) (bH)) (linearMap f u₀)) (linearMap g v₀) =
            hermitianCohomologySign Q.degree • ∑ i ∈ s',
              conj (restrictedHermitianEvaluation T (γK) hC (hK)
                (dualTensorHom ℂ T.V (DT).V
                  ((TensorProduct.comm ℂ (DT).V (Module.Dual ℂ T.V))
                    (CompactHecke.averageAtTrivial D hD i₀
                      (linearMap (Coeff β) (Gen (w' i) (z' i)) ⊗ₜ[ℂ]
                        linearMap (dT).inv (t' i)))) v₀) u₀)

set_option allowUnsafeReducibility true in
attribute [local irreducible] relativePairProjectiveResolutionArbitrary

theorem normalizedBottomLayerIncomingPairing
    (E : (BK) ≅ (RK))
    (hpair : Q.HasNormalizedBottomLayerExtPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E) :
    Q.HasNormalizedBottomLayerIncomingPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E := by
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) (hCred) T
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  letI := (tensorProduct (DT) (finiteDualModule hC T) hC).coaction
  intro f ξ hclass α s w z t₀ hξ
  let data := hpair f ξ hclass s w z t₀ hξ
  let ψ : (MX).cycles Q.degree := data.choose
  have hrec := data.choose_spec.1
  have hgen := data.choose_spec.2.1
  have heval := data.choose_spec.2.2
  let inverse := exists_derivedHermitianExtHomEquiv_inverse_cocycle
    D hD hDfin S hS hSfin (r) (hK) (hM) (γK) hC (γ) hB
    (ℓC) (hℓC) (hℓC₁) (ℓ) (hℓ) (hℓ₁) (η) (UM) (JX) Q.degree T ψ
  let β : T ⟶ (IC).cycles Q.degree := inverse.choose
  have hβ := inverse.choose_spec.1
  have hc := inverse.choose_spec.2
  refine ⟨ψ, β, hrec, ?_, hgen, ?_⟩
  · intro x t
    exact inverseHermitianExtCocycleCoefficient_evaluation
      D hD hDfin S hS hSfin (r) (hK) (hM) (γK) hC (γ) hB
      (ℓ) (hℓ) (hℓ₁) (fun _ ↦ rfl)
      (fun c ↦ (Q.compactLeviCoordinateConjugation_apply hreal c).symm)
      (UM) (JX) Q.degree T ψ β hc x t
  · intro g ξ' hg α' s' w' z' t' hξ' u₀ v₀
    let ζ := Q.compactBottomLayerStandardCycleLift hC hB T Z
      D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ Q.degree ξ'
    have hζ := Q.compactBottomLayerStandardCycleLift_sum hC hB T Z
      D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ Q.degree s' w' z' t' ξ' hξ'
    have he := derivedHermitianExtEvaluation_incoming_sum
      D hD hDfin S hS hSfin (r) (hK) (hM) (γK) hC (γ) hB
      (ℓC) (hℓC) (hℓC₁) (ℓ) (hℓ) (hℓ₁) (fun _ ↦ rfl)
      (fun c ↦ (Q.compactLeviCoordinateConjugation_apply hreal c).symm)
      (UM) (JX) Q.degree T (P.compactLiePair_full hC) i₀ h₀ T ψ β hβ ζ s'
      (fun i ↦ Gen (w' i) (z' i)) t' (by
        refine hζ.trans (Finset.sum_congr rfl ?_)
        intro i hmem
        with_unfolding_all rfl) u₀ v₀
    have hlift := Q.compactBottomLayerStandardCycleLift_lifts hC hB T Z
      D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ Q.degree g ξ' hg
    have hx : linearMap (StdA).inv
        (linearMap ((StdC).homologyπ Q.degree) (linearMap ζ v₀)) = linearMap g v₀ := by
      have h := congrArg (fun k ↦ linearMap k v₀) hlift
      have hinv := congrArg (fun k ↦ linearMap k (linearMap g v₀)) (StdA).hom_inv_id
      exact (congrArg (linearMap (StdA).inv) h).trans hinv
    rw [hx] at he
    exact (heval u₀ (linearMap g v₀)).trans
      ((derivedHermitianExtEvaluation_zsmul_unit
        D hD hDfin S hS hSfin (r) (hK) (hM) (γK) hC (γ) hB
        (ℓC) (hℓC) (hℓC₁) (ℓ) (hℓ) (hℓ₁) (η) (UM) (JX) Q.degree T
        (hermitianCohomologySign Q.degree) (χ ψ) u₀ (linearMap g v₀)).trans
          (congrArg (fun q ↦ hermitianCohomologySign Q.degree • q) he))


/-- One opposite-induced form gives the actual incoming pairing for every
finite compact type. The prescribed comparison is fixed before the type. -/
theorem exists_normalizedBottomLayerIncomingPairing :
    ∃ HA₀ : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
        (Q.ambientPairConjugation hreal),
      ∀ φ₀ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ,
        ∃ E : (BK) ≅ (RK),
          Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
            (Q.compactLeviOppositeDualDeterminant hC hB φ₀) E ∧
          ∀ (T₀ : PairModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T₀.V],
            Q.HasNormalizedBottomLayerIncomingPairing D hD hDfin S hS hSfin hC hB
              i₀ h₀ j₀ hj₀ Z T₀ hreal φ₀ bZ HA₀ E := by
  obtain ⟨HA₀, h⟩ := Q.exists_normalizedBottomLayerExtPairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ
  refine ⟨HA₀, ?_⟩
  intro φ₀
  obtain ⟨E, hE, hpair⟩ := h φ₀
  refine ⟨E, hE, ?_⟩
  intro T₀ _
  exact Q.normalizedBottomLayerIncomingPairing D hD hDfin S hS hSfin hC hB
    i₀ h₀ j₀ hj₀ Z T₀ hreal φ₀ bZ HA₀ E (hpair T₀)

end ClassicalFPP.ProperThetaStableParabolic


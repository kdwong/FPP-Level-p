import ClassicalFPP.CompactBottomLayerMultiplicityPairing
import ClassicalFPP.CompactBottomLayerLeviCorrespondence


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

attribute [local instance 100] LieRing.ofAssociativeRing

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

local instance leviPairingRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance leviPairingInjectives : EnoughInjectives (PairModule.{u} (MP)) := enoughInjectives (hM)
variable [EnoughProjectives (PairModule.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC))]
local instance leviPairingHasExt : HasExt.{u} (PairModule.{u} (MP)) :=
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

local notation "Gen" => Q.compactBottomLayerIncomingCoefficient S hS hC hB j₀ hj₀ Z

local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local notation "cU" => Q.compactOppositeDeterminantLeviCoaction hC hB Z
local notation "Adj" => Q.compactBottomLayerIncomingAdjoint
  D hD hDfin S hS hSfin hC hB j₀ hj₀ Z T hreal
local instance leviPairingSourceAddCommGroup : AddCommGroup (U) := TensorProduct.addCommGroup

set_option allowUnsafeReducibility true in
attribute [local irreducible] relativePairProjectiveResolutionArbitrary

private theorem completeTensorPresentation
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃]
    (q : M₁ ⊗[ℂ] (M₂ ⊗[ℂ] M₃)) :
    ∃ (α : Type u) (s : Finset α) (w : α → M₁) (z : α → M₂) (t : α → M₃),
      q = ∑ i ∈ s, w i ⊗ₜ[ℂ] (z i ⊗ₜ[ℂ] t i) := by
  classical
  obtain ⟨n, w, x, hq⟩ := TensorProduct.exists_sum_tmul_eq q
  choose m z t hx using fun i : Fin n ↦ TensorProduct.exists_sum_tmul_eq (x i)
  let embed : (Σ i : Fin n, Fin (m i)) ↪ ULift.{u} (Σ i : Fin n, Fin (m i)) :=
    ⟨ULift.up, fun _ _ h ↦ congrArg ULift.down h⟩
  refine ⟨ULift.{u} (Σ i : Fin n, Fin (m i)), Finset.univ.map embed,
    (fun i ↦ w i.down.1), (fun i ↦ z i.down.1 i.down.2),
    (fun i ↦ t i.down.1 i.down.2), ?_⟩
  rw [Finset.sum_map, Fintype.sum_sigma]
  calc
    q = ∑ i, w i ⊗ₜ[ℂ] x i := hq
    _ = _ := by
      simp_rw [hx, TensorProduct.tmul_sum]
      rfl

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)
local notation "pT" => Submodule.mkQ (actionCoinvariantRelations
  (LinearMap.comp (LieHom.toLinearMap (PairModule.action (OT)))
    (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical)))))
local notation "Phi" => Q.compactBottomLayer_compactHomIsoLeviHom hC hB T Z
  S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ (ℓ) (hℓ) (hℓ₁)

private theorem homologyRepresentative
    (C : ChainComplex (ModuleCat.{u} ℂ) ℕ) (n : ℕ) (x : C.homology n) :
    ∃ ξ : C.cycles n, C.homologyπ n ξ = x :=
  (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance x

private theorem projectedTensorPresentation
    {M₁ M₂ M₃ E₀ : Type u} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃]
    [AddCommGroup E₀] [Module ℂ E₀]
    (p : M₁ ⊗[ℂ] (M₂ ⊗[ℂ] M₃) →ₗ[ℂ] E₀)
    (q : M₁ ⊗[ℂ] (M₂ ⊗[ℂ] M₃)) (x : E₀) (hx : x = p q) :
    ∃ (α : Type u) (s : Finset α) (w : α → M₁) (z : α → M₂) (t : α → M₃),
      x = ∑ i ∈ s, p (w i ⊗ₜ[ℂ] (z i ⊗ₜ[ℂ] t i)) ∧
        x = p (∑ i ∈ s, w i ⊗ₜ[ℂ] (z i ⊗ₜ[ℂ] t i)) := by
  obtain ⟨α, s, w, z, t, hq⟩ := completeTensorPresentation q
  have hfull := hx.trans (congrArg p hq)
  exact ⟨α, s, w, z, t, hfull.trans (by rw [map_sum]), hfull⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem compactMultiplicityRepresentatives :
    letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
      rationalChainComodule (cN) (CY).coaction Q.degree
    ∀ f : T ⟶ (BK).obj (UM),
      ∃ ξ : (A).cycles Q.degree,
        (bU).hom f = (A).homologyπ Q.degree ξ ∧
        ∃ (α : Type u) (s : Finset α) (w : α → ⋀[ℂ]^Q.degree (N))
          (z : α → Z.V) (t : α → (TD).V),
          (A).iCycles Q.degree ξ = ∑ i ∈ s,
            compactAbsoluteChainProjection (cN) (CY).coaction Q.degree
              (w i ⊗ₜ[ℂ] (z i ⊗ₜ[ℂ] t i)) ∧
            (A).iCycles Q.degree ξ =
              compactAbsoluteChainProjection (cN) (CY).coaction Q.degree
                (∑ i ∈ s, w i ⊗ₜ[ℂ] (z i ⊗ₜ[ℂ] t i)) := by
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  intro f
  let cycleData := homologyRepresentative (A) Q.degree ((bU).hom f)
  let ξ : (A).cycles Q.degree := cycleData.choose
  let coefficientData :=
    Q.compactOppositeTopHomologyIso_inv_cycle hC hB (CY) S hS j₀ hj₀ ξ
  let q : Chains (N) (CY).V Q.degree := invariantChainInclusion
    ((CY).action.toLinearMap.comp
      (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical))))
    Q.degree coefficientData.choose
  refine ⟨ξ, cycleData.choose_spec.symm, ?_⟩
  have hraw : (A).iCycles Q.degree ξ =
      compactAbsoluteChainProjection (cN) (CY).coaction Q.degree q := coefficientData.choose_spec.2
  let projection := compactAbsoluteChainProjection (cN) (CY).coaction Q.degree
  have presentation := projectedTensorPresentation projection q ((A).iCycles Q.degree ξ) hraw
  exact presentation

/-- The original normalized derived pairing is the trace pairing of the
actual Levi correspondence and the actual incoming adjoint on every compact
multiplicity. Both equalities retain the original degree sign. -/
def HasLeviBottomLayerPairing (E : (BK) ≅ (RK))
    (bT : T.InvariantHermitianForm (γK)) (hbT : bT.toForm.Nondegenerate) : Prop :=
    letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) (hCred) T
    letI : TauCeti.Comodule ℂ B (U) := cU
    letI : TauCeti.Comodule ℂ B (QT) := cQT
    ∀ f : T ⟶ (BK).obj (UM),
      ∃ β : T ⟶ (IC).cycles Q.degree,
        (∀ (a : U) (t : T.V),
          bT.toForm t (Adj bT hbT β a) =
            (Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ)
              (((Phi).hom f).toLinearMap ((pT) t)) a) ∧
        ∀ (g : T ⟶ (BK).obj (UM)) (u₀ v₀ : T.V),
          restrictedHermitianFunctorEvaluation ((BK).obj (UM)) (γK) hC (hK)
              (linearMap ((formMap) E (δ) (bH)) (linearMap f u₀)) (linearMap g v₀) =
            hermitianCohomologySign Q.degree •
              ((conj (LinearMap.trace ℂ T.V ((Adj bT hbT β).comp
                  (((Phi).hom g).toLinearMap.comp (pT)))) /
                (Module.finrank ℂ T.V : ℂ)) * bT.toForm v₀ u₀)

/-- The original normalized derived Hermitian pairing, on all compact
multiplicities, is the trace pairing of the prescribed Levi correspondence
and its actual incoming adjoint. The comparison and degree sign are unchanged. -/
theorem normalizedBottomLayerIncomingPairing_levi
    (E : (BK) ≅ (RK))
    (hpair : Q.HasNormalizedBottomLayerIncomingPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E)
    (hT : T.IsIrreducible) (bT : T.InvariantHermitianForm (γK))
    (hbT : bT.toForm.Nondegenerate) :
    Q.HasLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E bT hbT := by
  unfold HasLeviBottomLayerPairing
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) (hCred) T
  letI : TauCeti.Comodule ℂ B (QT) := cQT
  letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
  letI : TauCeti.Comodule ℂ B (U) := cU
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  intro f
  let representatives :=
    Q.compactMultiplicityRepresentatives D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T f
  choose ξ hclass α s w z t hrep hprojection using representatives
  let qf : Chains (N) (CY).V Q.degree := ∑ i ∈ s, w i ⊗ₜ[ℂ] (z i ⊗ₜ[ℂ] t i)
  have hqf : (A).iCycles Q.degree ξ =
      compactAbsoluteChainProjection (cN) (CY).coaction Q.degree qf := hprojection
  have hFf := Q.compactBottomLayer_compactHomIsoLeviHom_coefficient hC hB Z T S hS j₀ hj₀
    D hD hDfin hSfin i₀ h₀ (ℓ) (hℓ) (hℓ₁) f ξ hclass qf hqf
  let data := Q.normalizedBottomLayerIncomingPairing_trace D hD hDfin S hS hSfin hC hB
    i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E hpair hT bT hbT f ξ hclass s w z t hrep
  let ψ : (MX).cycles Q.degree := data.choose
  let β : T ⟶ (IC).cycles Q.degree := data.choose_spec.choose
  have hcoef := data.choose_spec.choose_spec.2.1
  have hgen := data.choose_spec.choose_spec.2.2.1
  have heval := data.choose_spec.choose_spec.2.2.2
  have hadj := Q.compactBottomLayerIncomingAdjoint_evaluation D hD hDfin S hS hSfin hC hB
    j₀ hj₀ Z T hreal φ bZ bT hbT ψ β qf hcoef hgen
  refine ⟨β, ?_, ?_⟩
  · intro a t₁
    exact (hadj a t₁).trans (congrArg
      (fun v : U ↦ (Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ) v a)
      (LinearMap.congr_fun hFf t₁))
  · intro g u₀ v₀
    let representatives' :=
      Q.compactMultiplicityRepresentatives D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T g
    choose ξ' hg α' s' w' z' t' hrep' hprojection' using representatives'
    let qg : Chains (N) (CY).V Q.degree := ∑ i ∈ s', w' i ⊗ₜ[ℂ] (z' i ⊗ₜ[ℂ] t' i)
    have hqg : (A).iCycles Q.degree ξ' =
        compactAbsoluteChainProjection (cN) (CY).coaction Q.degree qg := hprojection'
    have hFg := Q.compactBottomLayer_compactHomIsoLeviHom_coefficient hC hB Z T S hS j₀ hj₀
      D hD hDfin hSfin i₀ h₀ (ℓ) (hℓ) (hℓ₁) g ξ' hg qg hqg
    exact (heval g ξ' hg s' w' z' t' hrep' u₀ v₀).trans
      (congrArg (fun k : T.V →ₗ[ℂ] U ↦ hermitianCohomologySign Q.degree •
        ((conj (LinearMap.trace ℂ T.V ((Adj bT hbT β).comp k)) /
          (Module.finrank ℂ T.V : ℂ)) * bT.toForm v₀ u₀)) hFg)


/-- One opposite-induced form and one prescribed compact comparison give the
actual Levi trace pairing simultaneously for all finite irreducible compact
types and all nondegenerate invariant reference forms. -/
theorem exists_normalizedBottomLayerLeviPairing :
    ∃ HA₀ : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
        (Q.ambientPairConjugation hreal),
      ∀ φ₀ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ,
        ∃ E : (BK) ≅ (RK),
          Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
            (Q.compactLeviOppositeDualDeterminant hC hB φ₀) E ∧
          ∀ (T₀ : PairModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T₀.V]
            (hT₀ : T₀.IsIrreducible) (bT₀ : T₀.InvariantHermitianForm (γK))
            (hbT₀ : bT₀.toForm.Nondegenerate),
            Q.HasLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
              i₀ h₀ j₀ hj₀ Z T₀ hreal φ₀ bZ HA₀ E bT₀ hbT₀ := by
  obtain ⟨HA₀, h⟩ := Q.exists_normalizedBottomLayerIncomingPairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ
  refine ⟨HA₀, ?_⟩
  intro φ₀
  obtain ⟨E, hE, hpair⟩ := h φ₀
  refine ⟨E, hE, ?_⟩
  intro T₀ _ hT₀ bT₀ hbT₀
  exact Q.normalizedBottomLayerIncomingPairing_levi
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T₀ hreal φ₀ bZ HA₀
    E (hpair T₀) hT₀ bT₀ hbT₀

end ClassicalFPP.ProperThetaStableParabolic


import ClassicalFPP.CompactBottomLayerLeviPairing
import ClassicalFPP.HermitianQuotient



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
local notation "r" => Q.compactLiePairRestriction hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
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

local instance quotientPairingRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance quotientPairingInjectives : EnoughInjectives (Representations.{u} (MP)) := enoughInjectives (hM)
variable [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]
local instance quotientPairingHasExt : HasExt.{u} (Representations.{u} (MP)) :=
  @hasExt_of_enoughInjectives (Representations.{u} (MP)) _ _
    (inferInstanceAs (LocallySmall.{u} (Representations.{u} (MP)))) _

local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "HU" => Q.oppositeInducedCompactHermitianForm hC Z hreal HA
local notation "HD" => restrictedHermitianDualFunctor (γ) hB (hM)
local notation "V" => Functor.obj (HD) (op (UM))
local notation "bH" => InvariantHermitianForm.toDualMorphism (HU) hB (hM)
local notation "BK" => bernsteinDerived D hD hDfin S hS hSfin (r) (hK) (hM) Q.degree
local notation "RK" => zuckermanDerived (hK) (hM) Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "η" => hermitianInductionComparison (r) (hK) (hM) (γK) hC (γ) hB
  (fun _ ↦ rfl) (fun c ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal c))
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin (r) (hK) (hM))
  (completedRestrictionDualIso D hD hDfin S hS hSfin (r) (hK) (hM) hC hB)
local notation "δ" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin (r) (hK) (hM)
  (γK) hC (γ) hB (ℓC) (hℓC) (hℓC₁) (ℓ) (hℓ) (hℓ₁) (η) Q.degree
local notation "formMap" => bernsteinDerivedFormMap D hD hDfin S hS hSfin (r) (hK) (hM) (γK) hC (γ) hB
set_option allowUnsafeReducibility true in
attribute [local irreducible] inverseHermitianExtCocycleTest inverseHermitianExtCocycleCoefficient

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local notation "cU" => Q.compactOppositeDeterminantLeviCoaction hC hB Z
local notation "Adj" => Q.compactBottomLayerIncomingAdjoint
  D hD hDfin S hS hSfin hC hB j₀ hj₀ Z T hreal
local instance quotientPairingSourceAddCommGroup : AddCommGroup (U) := TensorProduct.addCommGroup

set_option allowUnsafeReducibility true in
attribute [local irreducible] relativePairProjectiveResolutionArbitrary

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "RT" => actionCoinvariantRelations
  (LinearMap.comp (LieHom.toLinearMap (Representations.action (OT)))
    (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical))))
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)
local notation "pT" => Submodule.mkQ (RT)
local notation "Phi" => Q.compactBottomLayer_compactHomIsoLeviHom hC hB T Z
  S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ (ℓ) (hℓ) (hℓ₁)
local notation "bS" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ

local instance quotientPairingTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance quotientPairingQuotientAddCommGroup : AddCommGroup (QT) :=
  Submodule.Quotient.addCommGroup _

/-- The positive reference form on the ACTUAL nilradical quotient is induced
by the original compact-type form through its actual orthogonal section. -/
def compactBottomLayerQuotientReferenceForm
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) :
    (QT) →ₗ⋆[ℂ] (QT) →ₗ[ℂ] ℂ :=
  hermitianQuotientForm bT.toForm (RT)
    (isCompl_hermitianOrthogonal_of_positive bT.toForm bT.hermitian hpos (RT))

theorem compactBottomLayerQuotientReferenceForm_symm
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) :
    (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos).IsSymm :=
  hermitianQuotientForm_symm bT.toForm (RT) _ bT.hermitian

theorem compactBottomLayerQuotientReferenceForm_positive
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) (q : QT) (hq : q ≠ 0) :
    0 < (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos q q).re :=
  hermitianQuotientForm_positive bT.toForm (RT) _ hpos q hq

/-- The actual derived pairing is the trace pairing on the actual Levi
nilradical quotient, with its induced positive reference form. -/
def HasQuotientLeviBottomLayerPairing (E : (BK) ≅ (RK))
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) : Prop :=
  letI : TauCeti.Comodule ℂ B (U) := cU
  letI : TauCeti.Comodule ℂ B (QT) := cQT
  ∀ f : T ⟶ (BK).obj (UM),
    ∃ Bf : (U) →ₗ[ℂ] (QT),
      (∀ (q : QT) (a : U),
        Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos q (Bf a) =
          (bS) (((Phi).hom f).toLinearMap q) a) ∧
      ∀ (g : T ⟶ (BK).obj (UM)) (u₀ v₀ : T.V),
        restrictedHermitianFunctorEvaluation ((BK).obj (UM)) (γK) hC (hK)
            (linearMap ((formMap) E (δ) (bH)) (linearMap f u₀)) (linearMap g v₀) =
          hermitianCohomologySign Q.degree •
            ((conj (LinearMap.trace ℂ (QT) (Bf.comp ((Phi).hom g).toLinearMap)) /
              (Module.finrank ℂ T.V : ℂ)) * bT.toForm v₀ u₀)

/-- The quotient adjoint is the ORIGINAL incoming adjoint followed by the
ACTUAL nilradical quotient. The inducing form may be indefinite. -/
theorem normalizedBottomLayerLeviPairing_quotient
    (E : (BK) ≅ (RK)) (bT : T.InvariantHermitianForm (γK))
    (hbT : bT.toForm.Nondegenerate)
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hpair : Q.HasLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E bT hbT) :
    Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E bT hpos := by
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) (hCred) T
  letI : TauCeti.Comodule ℂ B (U) := cU
  letI : TauCeti.Comodule ℂ B (QT) := cQT
  unfold HasQuotientLeviBottomLayerPairing
  intro f
  let data := hpair f
  let incoming : (U) →ₗ[ℂ] T.V := Adj bT hbT data.choose
  let quotientAdjoint : (U) →ₗ[ℂ] (QT) := (pT).comp incoming
  have horth := isCompl_hermitianOrthogonal_of_positive bT.toForm bT.hermitian hpos (RT)
  have hadj := data.choose_spec.1
  have hquotient := hermitianQuotient_adjoint bT.toForm (RT) horth
    (bS) ((Phi).hom f).toLinearMap incoming (fun t a ↦ hadj a t)
  refine ⟨quotientAdjoint, hquotient, ?_⟩
  intro g u₀ v₀
  have htrace := trace_comp_actualQuotient (RT) incoming ((Phi).hom g).toLinearMap
  exact (data.choose_spec.2 g u₀ v₀).trans
    (congrArg (fun c : ℂ ↦ hermitianCohomologySign Q.degree •
      ((conj c / (Module.finrank ℂ T.V : ℂ)) * bT.toForm v₀ u₀)) htrace)

/-- One original opposite-induced form and one normalized compact comparison
give the actual quotient trace pairing simultaneously for all finite compact
types with positive invariant reference form. -/
theorem exists_normalizedBottomLayerQuotientLeviPairing :
    ∃ HA₀ : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
        (Q.ambientPairConjugation hreal),
      ∀ φ₀ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ,
        ∃ E : (BK) ≅ (RK),
          Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
            (Q.compactLeviOppositeDualDeterminant hC hB φ₀) E ∧
          ∀ (T₀ : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T₀.V]
            (hT₀ : T₀.IsIrreducible) (bT₀ : T₀.InvariantHermitianForm (γK))
            (hbT₀ : bT₀.toForm.Nondegenerate)
            (hpos₀ : ∀ t : T₀.V, t ≠ 0 → 0 < (bT₀.toForm t t).re),
            Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
              i₀ h₀ j₀ hj₀ Z T₀ hreal φ₀ bZ HA₀ E bT₀ hpos₀ := by
  obtain ⟨HA₀, h⟩ := Q.exists_normalizedBottomLayerLeviPairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ
  refine ⟨HA₀, ?_⟩
  intro φ₀
  obtain ⟨E, hE, hpair⟩ := h φ₀
  refine ⟨E, hE, ?_⟩
  intro T₀ _ hT₀ bT₀ hbT₀ hpos₀
  exact Q.normalizedBottomLayerLeviPairing_quotient
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T₀ hreal φ₀ bZ HA₀
    E bT₀ hbT₀ hpos₀ (hpair T₀ hT₀ bT₀ hbT₀)

end ClassicalFPP.ProperThetaStableParabolic

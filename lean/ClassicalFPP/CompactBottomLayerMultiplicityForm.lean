import ClassicalFPP.FiniteHermitianAdjoint
import ClassicalFPP.CompactBottomLayerLeviPairing
import ClassicalFPP.HermitianMultiplicityTrace
import ClassicalFPP.HermitianMultiplicityTracePositive
import ClassicalFPP.CompactBottomLayerQuotientInvariant



noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.PairHecke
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
  (Z : GKModule.{u} Q.leviPair)
  (T : GKModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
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

local instance multiplicityFormRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance multiplicityFormInjectives : EnoughInjectives (GKModule.{u} (MP)) := enoughInjectives (hM)
variable [EnoughProjectives (GKModule.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (GKModule.{u} (Q.compactLieAtLeviGroup hC))]
local instance multiplicityFormHasExt : HasExt.{u} (GKModule.{u} (MP)) :=
  @hasExt_of_enoughInjectives (GKModule.{u} (MP)) _ _
    (inferInstanceAs (LocallySmall.{u} (GKModule.{u} (MP)))) _

local notation "UM" => StableSubmodule.asGKModule (Q.oppositeInducedCompactSubmodule hC Z)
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
local instance multiplicityFormSourceAddCommGroup : AddCommGroup (U) := TensorProduct.addCommGroup

set_option allowUnsafeReducibility true in
attribute [local irreducible] relativePairProjectiveResolutionArbitrary

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "RT" => actionCoinvariantRelations
  (LinearMap.comp (LieHom.toLinearMap (GKModule.action (OT)))
    (LieHom.toLinearMap (LieSubalgebra.incl (Q.compactOppositeNilradical))))
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)
local notation "pT" => Submodule.mkQ (RT)
local notation "Phi" => Q.compactBottomLayer_compactHomIsoLeviHom hC hB T Z
  S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ (ℓ) (hℓ) (hℓ₁)
local notation "bS" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ

local instance multiplicityFormTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance multiplicityFormQuotientAddCommGroup : AddCommGroup (QT) :=
  Submodule.Quotient.addCommGroup _


local instance multiplicityFormQuotientCoaction : TauCeti.Comodule ℂ B (QT) := cQT
local instance multiplicityFormSourceCoaction : TauCeti.Comodule ℂ B (U) := cU
local notation "M" => TauCeti.Comodule.Hom ℂ B (QT) (U)
local instance multiplicityFormHomAddCommGroup : AddCommGroup (M) :=
  Module.addCommMonoidToAddCommGroup ℂ

private def underlyingMultiplicity : (M) →ₗ[ℂ] ((QT) →ₗ[ℂ] (U)) where
  toFun f := f.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [EnoughProjectives (GKModule.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (GKModule.{u} (Q.compactLieAtLeviGroup hC))] in
private theorem quotientReference_nondegenerate
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) :
    (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos).Nondegenerate := by
  unfold compactBottomLayerQuotientReferenceForm
  exact nondegenerate_of_diagonal_positive _
    (hermitianQuotientForm_positive bT.toForm _ _ hpos)

omit [EnoughProjectives (GKModule.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (GKModule.{u} (Q.compactLieAtLeviGroup hC))] in
/-- Every actual rational Levi multiplicity has an adjoint for the original
quotient reference form, independently of any induction comparison. -/
theorem compactBottomLayerLeviMultiplicityAdjoint_exists
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) (m : M) :
    ∃ A : (U) →ₗ[ℂ] (QT), ∀ q a,
      Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos q (A a) =
        (bS) (m.toLinearMap q) a := by
  exact exists_finiteHermitianAdjoint
    (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos)
    (Q.quotientReference_nondegenerate hC hB T hreal bT hpos).2 (bS) m.toLinearMap

/-- The Hermitian trace form on the ACTUAL rational Levi Hom space, defined
solely from the original positive compact reference and inducing forms. -/
def compactBottomLayerLeviMultiplicityForm (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) :
    (M) →ₗ⋆[ℂ] (M) →ₗ[ℂ] ℂ :=
  hermitianMultiplicityTraceForm
    (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos)
    (Q.quotientReference_nondegenerate hC hB T hreal bT hpos).2 (bS)
    (Q.underlyingMultiplicity hC hB Z T)
    (Q.compactBottomLayerLeviMultiplicityAdjoint_exists hC hB Z T hreal φ bZ bT hpos)

omit [EnoughProjectives (GKModule.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (GKModule.{u} (Q.compactLieAtLeviGroup hC))] in
/-- The inducing form may be indefinite or degenerate. -/
theorem compactBottomLayerLeviMultiplicityForm_symm
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) :
    (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos).IsSymm := by
  exact hermitianMultiplicityTraceForm_symm
    (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos)
    (Q.quotientReference_nondegenerate hC hB T hreal bT hpos).2 (bS)
    (Q.underlyingMultiplicity hC hB Z T)
    (Q.compactBottomLayerLeviMultiplicityAdjoint_exists hC hB Z T hreal φ bZ bT hpos)
    (by
      unfold compactBottomLayerQuotientReferenceForm
      exact hermitianQuotientForm_symm bT.toForm _ _ bT.hermitian)
    (Q.quotientReference_nondegenerate hC hB T hreal bT hpos).1
    (Q.compactBottomLayerCoefficientSourceForm_symm hC hB hreal Z φ bZ)

/-- Positivity of the actual Levi multiplicity trace requires no simplicity
assumption on the compact nilradical coinvariants. -/
theorem compactBottomLayerLeviMultiplicityForm_positive_general
    (bT : T.InvariantHermitianForm (γK))
    (hposT : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hposZ : ∀ z : Z.V, z ≠ 0 → 0 < (bZ.toForm z z).re)
    (m : M) (hm : m ≠ 0) :
    0 < (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hposT m m).re := by
  have hm' : (Q.underlyingMultiplicity hC hB Z T) m ≠ 0 :=
    fun hz ↦ hm (TauCeti.Comodule.Hom.toLinearMap_injective hz)
  exact hermitianMultiplicityTraceForm_positive_of_nonzero
    (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hposT)
    (Q.quotientReference_nondegenerate hC hB T hreal bT hposT).2
    (bS) (Q.underlyingMultiplicity hC hB Z T)
    (Q.compactBottomLayerLeviMultiplicityAdjoint_exists hC hB Z T hreal φ bZ bT hposT)
    (Q.compactBottomLayerQuotientReferenceForm_symm hC hB T hreal bT hposT)
    (Q.compactBottomLayerQuotientReferenceForm_positive hC hB T hreal bT hposT)
    ((Q.compactBottomLayerCoefficientSourceForm_positive_iff hC hB hreal Z φ bZ).mpr hposZ)
    m hm'

omit [EnoughProjectives (GKModule.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (GKModule.{u} (Q.compactLieAtLeviGroup hC))] in
/-- Every adjoint satisfying the original identity computes this same form. -/
theorem compactBottomLayerLeviMultiplicityForm_eq_trace
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (m n : M) (A : (U) →ₗ[ℂ] (QT))
    (hA : ∀ q a, Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos q (A a) =
      (bS) (m.toLinearMap q) a) :
    Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos m n =
      LinearMap.trace ℂ (QT) (A.comp n.toLinearMap) := by
  exact hermitianMultiplicityTraceForm_eq_trace
    (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos)
    (Q.quotientReference_nondegenerate hC hB T hreal bT hpos).2 (bS)
    (Q.underlyingMultiplicity hC hB Z T)
    (Q.compactBottomLayerLeviMultiplicityAdjoint_exists hC hB Z T hreal φ bZ bT hpos) m n A hA

/-- The ORIGINAL compact derived pairing is the same independently defined
Hermitian Levi multiplicity form, with the original sign and denominator dim(T). -/
theorem normalizedBottomLayerQuotientPairing_multiplicityForm
    (E : (BK) ≅ (RK)) (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hp : Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E bT hpos)
    (f g : T ⟶ (BK).obj (UM)) (u₀ v₀ : T.V) :
    restrictedHermitianFunctorEvaluation ((BK).obj (UM)) (γK) hC (hK)
        (linearMap ((formMap) E (δ) (bH)) (linearMap f u₀)) (linearMap g v₀) =
      hermitianCohomologySign Q.degree •
        ((conj (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos
          ((Phi).hom f) ((Phi).hom g)) /
          (Module.finrank ℂ T.V : ℂ)) * bT.toForm v₀ u₀) := by
  let data := hp f
  have htrace := Q.compactBottomLayerLeviMultiplicityForm_eq_trace
    hC hB Z T hreal φ bZ bT hpos ((Phi).hom f) ((Phi).hom g) data.choose data.choose_spec.1
  exact (data.choose_spec.2 g u₀ v₀).trans
    (congrArg (fun c : ℂ ↦ hermitianCohomologySign Q.degree •
      ((conj c / (Module.finrank ℂ T.V : ℂ)) * bT.toForm v₀ u₀)) htrace.symm)

/-- One original form and one normalized compact comparison per determinant
coordinate supply the actual multiplicity-form identity for all compact types. -/
theorem exists_normalizedBottomLayerLeviMultiplicityForm :
    ∃ HA₀ : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
        (Q.ambientPairConjugation hreal),
      ∀ φ₀ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ,
        ∃ E₀ : (BK) ≅ (RK),
          Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
            (Q.compactLeviOppositeDualDeterminant hC hB φ₀) E₀ ∧
          ∀ (T₀ : GKModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T₀.V]
            (hT₀ : T₀.IsIrreducible) (bT₀ : T₀.InvariantHermitianForm (γK))
            (hbT₀ : bT₀.toForm.Nondegenerate)
            (hpos₀ : ∀ t : T₀.V, t ≠ 0 → 0 < (bT₀.toForm t t).re),
            ∃ hp₀ : Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
                i₀ h₀ j₀ hj₀ Z T₀ hreal φ₀ bZ HA₀ E₀ bT₀ hpos₀,
              (Q.compactBottomLayerLeviMultiplicityForm
                hC hB Z T₀ hreal φ₀ bZ bT₀ hpos₀).IsSymm := by
  obtain ⟨HA₀, h⟩ := Q.exists_normalizedBottomLayerQuotientLeviPairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ
  refine ⟨HA₀, ?_⟩
  intro φ₀
  obtain ⟨E₀, hE₀, hp⟩ := h φ₀
  refine ⟨E₀, hE₀, ?_⟩
  intro T₀ _ hT₀ bT₀ hbT₀ hpos₀
  exact ⟨hp T₀ hT₀ bT₀ hbT₀ hpos₀,
    Q.compactBottomLayerLeviMultiplicityForm_symm hC hB Z T₀ hreal φ₀ bZ bT₀ hpos₀⟩

end ClassicalFPP.ProperThetaStableParabolic

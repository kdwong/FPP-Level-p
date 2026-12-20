import ClassicalFPP.CompactBottomLayerLeviAdjoint
import ClassicalFPP.CompactBottomLayerIncomingLinear
import ClassicalFPP.HermitianCompactRestriction
import ClassicalFPP.RationalHermitianAdjoint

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

local instance adjointLinearRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance adjointLinearInjectives : EnoughInjectives (PairModule.{u} (MP)) := enoughInjectives (hM)
variable [EnoughProjectives (PairModule.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC))]
local instance adjointLinearHasExt : HasExt.{u} (PairModule.{u} (MP)) :=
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
local notation "bS" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ

local instance incomingAdjointSourceAddCommGroup : AddCommGroup (U) := TensorProduct.addCommGroup

set_option allowUnsafeReducibility true in
attribute [local irreducible] relativePairProjectiveResolutionArbitrary

/-- The actual incoming reciprocity coefficient followed by the actual
inverse reference-form isomorphism, on the full inducing coefficient. -/
def compactBottomLayerIncomingAdjoint
    (bT : T.InvariantHermitianForm (γK)) (hbT : bT.toForm.Nondegenerate)
    (β : T ⟶ (IC).cycles Q.degree) : (U) →ₗ[ℂ] T.V :=
  (linearMap (finiteInvariantHermitianDualIso T (γK) hC (hK) bT hbT).inv).comp
    ((linearMap (Coeff β)).comp (Q.compactBottomLayerIncomingLinearCoefficient S hS hC hB j₀ hj₀ Z))

local notation "Adj" => Q.compactBottomLayerIncomingAdjoint
  D hD hDfin S hS hSfin hC hB j₀ hj₀ Z T hreal

/-- The adjoint retains the original reciprocal coefficient on pure tensors. -/
theorem compactBottomLayerIncomingAdjoint_tmul
    (bT : T.InvariantHermitianForm (γK)) (hbT : bT.toForm.Nondegenerate)
    (β : T ⟶ (IC).cycles Q.degree) (w : ⋀[ℂ]^Q.degree (N)) (z : Z.V) :
    Adj bT hbT β (w ⊗ₜ[ℂ] z) =
      linearMap (finiteInvariantHermitianDualIso T (γK) hC (hK) bT hbT).inv
        (linearMap (Coeff β) (Gen w z)) := by
  exact congrArg (fun x ↦ linearMap (finiteInvariantHermitianDualIso T (γK) hC (hK) bT hbT).inv
    (linearMap (Coeff β) x))
      (Q.compactBottomLayerIncomingLinearCoefficient_tmul S hS hC hB j₀ hj₀ Z w z)

/-- The actual incoming adjoint and original normalized Levi map satisfy
the original Hermitian adjoint identity on EVERY coefficient vector. -/
theorem compactBottomLayerIncomingAdjoint_evaluation
    (bT : T.InvariantHermitianForm (γK)) (hbT : bT.toForm.Nondegenerate)
    (ψ : (MX).cycles Q.degree) (β : T ⟶ (IC).cycles Q.degree)
    (q : Chains (N) (CY).V Q.degree)
    (hcoef : ∀ (x : ((JX).complex.X Q.degree).V) (t : T.V),
      restrictedHermitianEvaluation T (γK) hC (hK) (linearMap (Coeff β) x) t =
        restrictedHermitianEvaluation (Tr) (γ) hB (hM)
          (linearMap ((MX).iCycles Q.degree ψ) x) t)
    (hgen :
      letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
        rationalChainComodule (cN) (CY).coaction Q.degree
      ∀ (w : ⋀[ℂ]^Q.degree (N)) (z : Z.V) (t : T.V),
        restrictedHermitianEvaluation (Tr) (γ) hB (hM)
          (linearMap ((MX).iCycles Q.degree ψ) (Gen w z)) t =
            conj (Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ
              (w ⊗ₜ[ℂ] z) t (CompactHecke.averageAtTrivial S hS j₀ q))) :
    letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
    letI : TauCeti.Comodule ℂ B (U) := cU
    ∀ (a : U) (t : T.V), bT.toForm t (Adj bT hbT β a) =
      (bS) ((Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q).toLinearMap t) a := by
  letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
  letI : TauCeti.Comodule ℂ B (U) := cU
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  intro a t
  have he : (bT.toForm t).comp (Adj bT hbT β) =
      (bS) ((Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q).toLinearMap t) := by
    apply TensorProduct.ext'
    intro w z
    exact (congrArg (bT.toForm t)
      (Q.compactBottomLayerIncomingAdjoint_tmul D hD hDfin S hS hSfin hC hB
        j₀ hj₀ Z T hreal bT hbT β w z)).trans
      (Q.compactBottomLayerIncomingCoefficient_leviAdjoint D hD hDfin S hS hSfin hC hB
        j₀ hj₀ Z T hreal φ bZ bT hbT ψ β q hcoef hgen w z t)
  exact LinearMap.congr_fun he a

/-- Invariance of the original two forms proves rational compact Levi
equivariance of the actual incoming adjoint. -/
theorem compactBottomLayerIncomingAdjoint_colinear
    (bT : T.InvariantHermitianForm (γK)) (hbT : bT.toForm.Nondegenerate)
    (β : T ⟶ (IC).cycles Q.degree) (q : Chains (N) (CY).V Q.degree) :
    letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
    letI : TauCeti.Comodule ℂ B (U) := cU
    (∀ (a : U) (t : T.V), bT.toForm t (Adj bT hbT β a) =
      (bS) ((Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q).toLinearMap t) a) →
    (Adj bT hbT β).rTensor B ∘ₗ (cU).coact = (Tr).coaction.coact ∘ₗ (Adj bT hbT β) := by
  letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
  letI : TauCeti.Comodule ℂ B (U) := cU
  intro hadj
  exact hermitianAdjoint_colinear (γ).coordinate hB (Tr).coaction (cU)
    bT.toForm hbT.2 (bS)
    (InvariantHermitianForm.compactInvariant_restrictCompact (r) (γK) (γ)
      (fun c ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal c)) bT)
    (Q.compactBottomLayerCoefficientSourceForm_atPoint hC hB hreal Z φ bZ)
    (Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q)
    (Adj bT hbT β)
    (fun t a ↦ hadj a t)

/-- The actual incoming adjoint as a rational compact Levi morphism. -/
def compactBottomLayerIncomingAdjointHom
    (bT : T.InvariantHermitianForm (γK)) (hbT : bT.toForm.Nondegenerate)
    (β : T ⟶ (IC).cycles Q.degree) (q : Chains (N) (CY).V Q.degree) :
    letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
    letI : TauCeti.Comodule ℂ B (U) := cU
    (∀ (a : U) (t : T.V), bT.toForm t (Adj bT hbT β a) =
      (bS) ((Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q).toLinearMap t) a) →
      TauCeti.Comodule.Hom ℂ B (U) (Tr).V := by
  letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
  letI : TauCeti.Comodule ℂ B (U) := cU
  intro hadj
  exact ⟨Adj bT hbT β, Q.compactBottomLayerIncomingAdjoint_colinear D hD hDfin S hS hSfin hC hB
    j₀ hj₀ Z T hreal φ bZ bT hbT β q hadj⟩

end ClassicalFPP.ProperThetaStableParabolic


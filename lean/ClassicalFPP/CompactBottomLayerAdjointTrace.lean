import ClassicalFPP.CompactBottomLayerIncomingAdjoint
import ClassicalFPP.RationalMultiplicityTrace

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

/-- A finite representative of a relative chain, with exterior factor
in `D`, inducing coefficient in `E` and compact type `F`. -/
def compactMultiplicityTensorSum {D E F : Type u} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {α : Type u} (s : Finset α) (w : α → D) (z : α → E) (t : α → Module.Dual ℂ F) :
    D ⊗[ℂ] (E ⊗[ℂ] Module.Dual ℂ F) :=
  ∑ i ∈ s, w i ⊗ₜ[ℂ] (z i ⊗ₜ[ℂ] t i)

/-- The contraction of a finite sum is computed termwise, independently
of whether its summands represent cycles. -/
private theorem contract_assoc_sum {D E F : Type u} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (a : D ⊗[ℂ] E →ₗ[ℂ] F) (b : D → E → F) (ha : ∀ x y, a (x ⊗ₜ[ℂ] y) = b x y)
    (g : Module.Dual ℂ F → Module.Dual ℂ F) (hg : ∀ t, g t = t)
    {α : Type u} (s : Finset α) (w : α → D) (z : α → E) (t : α → Module.Dual ℂ F) :
    contractRight ℂ F (TensorProduct.map a LinearMap.id
      ((TensorProduct.assoc ℂ D E (Module.Dual ℂ F)).symm
        (compactMultiplicityTensorSum s w z t))) =
      ∑ i ∈ s, Module.Dual.eval ℂ F (b (w i) (z i)) (g (t i)) := by
  simp only [compactMultiplicityTensorSum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← ha, hg]
  rfl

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
local notation "ℓ" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hℓ" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "hℓ₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀
local notation "γ" => Q.compactLieAtLeviGroupConjugation hC hreal
local notation "γK" => P.compactLiePairConjugation hC hreal
local notation "Tr" => restrictCompact (r) T

local instance adjointTraceRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance adjointTraceInjectives : EnoughInjectives (Representations.{u} (MP)) := enoughInjectives (hM)
variable [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]
local instance adjointTraceHasExt : HasExt.{u} (Representations.{u} (MP)) :=
  @hasExt_of_enoughInjectives (Representations.{u} (MP)) _ _
    (inferInstanceAs (LocallySmall.{u} (Representations.{u} (MP)))) _

local notation "TD" => finiteDualModule hB (Tr)
local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "HD" => restrictedHermitianDualFunctor (γ) hB (hM)
local notation "V" => Functor.obj (HD) (op (UM))
local notation "JX" => relativePairProjectiveResolutionArbitrary
  (H) (MP) (HP) (hM) (hi) hB (hinc) (hder) (hH) (UM) (ℓ) (hℓ) (hℓ₁)
local notation "MX" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (JX))
  ℂ (Functor.obj (HD) (op (Tr)))

set_option allowUnsafeReducibility true in
attribute [local irreducible] inverseHermitianExtCocycleTest inverseHermitianExtCocycleCoefficient

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

local notation "IH" => restrictedHermitianDual_injectiveResolution (γ) hB (hM)
  (ℓ) (hℓ) (hℓ₁) (UM) (JX)
local notation "Γ" => zuckermanFunctor (Q := (MP)) (hK) Q.restriction.toCoalgHom.toLinearMap
local notation "IC" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ))
  (InjectiveResolution.cocomplex (IH))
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

local instance adjointTraceSourceAddCommGroup : AddCommGroup (U) := TensorProduct.addCommGroup

set_option allowUnsafeReducibility true in
attribute [local irreducible] relativePairProjectiveResolutionArbitrary

local notation "Adj" => Q.compactBottomLayerIncomingAdjoint
  D hD hDfin S hS hSfin hC hB j₀ hj₀ Z T hreal

/-- The trace of the actual incoming adjoint against the original Levi
multiplicity map is its contraction on the original unaveraged coefficient. -/
theorem compactBottomLayerIncomingAdjoint_trace
    (bT : T.InvariantHermitianForm (γK)) (hbT : bT.toForm.Nondegenerate)
    (β : T ⟶ (IC).cycles Q.degree) (q : Chains (N) (CY).V Q.degree) :
    letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
    letI : TauCeti.Comodule ℂ B (U) := cU
    (∀ (a : U) (t : T.V), bT.toForm t (Adj bT hbT β a) =
      (bS) ((Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q).toLinearMap t) a) →
    ∀ q' : Chains (N) (CY).V Q.degree,
    LinearMap.trace ℂ T.V ((Adj bT hbT β).comp
      (Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q').toLinearMap) =
      contractRight ℂ T.V (TensorProduct.map (Adj bT hbT β) LinearMap.id
        ((TensorProduct.assoc ℂ (⋀[ℂ]^Q.degree (N)) Z.V (TD).V).symm q')) := by
  letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
  letI : TauCeti.Comodule ℂ B (U) := cU
  let restrictedTypeCoaction : TauCeti.Comodule ℂ B T.V := (Tr).coaction
  letI : TauCeti.Comodule ℂ B T.V := restrictedTypeCoaction
  letI := finiteDual restrictedTypeCoaction hB
  letI := TauCeti.Comodule.tensor ℂ B (U) (Module.Dual ℂ T.V)
  intro hadj q'
  let incomingMorphism : TauCeti.Comodule.Hom ℂ B (U) T.V :=
    Q.compactBottomLayerIncomingAdjointHom D hD hDfin S hS hSfin hC hB
    j₀ hj₀ Z T hreal φ bZ bT hbT β q hadj
  let x : (U) ⊗[ℂ] Module.Dual ℂ T.V :=
    (TensorProduct.assoc ℂ (⋀[ℂ]^Q.degree (N)) Z.V (TD).V).symm q'
  have hA : incomingMorphism.toLinearMap = Adj bT hbT β := rfl
  have hF : (rightDualCoinvariantHomEquiv (W := T.V) («U» := U) restrictedTypeCoaction (cU) hB S hS j₀ hj₀
      ((CompactHecke.coinvariantRelations B _).mkQ x)).toLinearMap =
      (Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q').toLinearMap := rfl
  have h := trace_comp_rightDualCoinvariantHomEquiv_mkQ (W := T.V) («U» := U)
    restrictedTypeCoaction (cU) hB S hS j₀ hj₀ incomingMorphism x
  simpa only [hA, hF, x] using h

local notation "chainSum" => compactMultiplicityTensorSum
  (D := ⋀[ℂ]^Q.degree (N)) (E := Z.V) (F := T.V)

set_option maxHeartbeats 2200000 in
/-- On complete finite coefficient representatives the trace is the
original reciprocal-coefficient sum, retaining the ACTUAL inverse
contragredient restriction map. No summand-cycle assumption is made. -/
theorem compactBottomLayerIncomingAdjoint_trace_sum
    (bT : T.InvariantHermitianForm (γK)) (hbT : bT.toForm.Nondegenerate)
    (β : T ⟶ (IC).cycles Q.degree) (q : Chains (N) (CY).V Q.degree) :
    letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
    letI : TauCeti.Comodule ℂ B (U) := cU
    (∀ (a : U) (t : T.V), bT.toForm t (Adj bT hbT β a) =
      (bS) ((Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q).toLinearMap t) a) →
    ∀ {α : Type u} (s : Finset α) (w : α → ⋀[ℂ]^Q.degree (N))
      (z : α → Z.V) (t₀ : α → (TD).V),
    LinearMap.trace ℂ T.V ((Adj bT hbT β).comp
      (Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀
        (chainSum s w z t₀)).toLinearMap) =
      ∑ i ∈ s, Module.Dual.eval ℂ T.V
        (linearMap (finiteInvariantHermitianDualIso T (γK) hC (hK) bT hbT).inv
          (linearMap (Coeff β) (Gen (w i) (z i)))) (linearMap (dT).inv (t₀ i)) := by
  letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
  letI : TauCeti.Comodule ℂ B (U) := cU
  intro hadj α s w z t₀
  have hinv (x : (TD).V) : linearMap (dT).inv x = x := by
    have hcancel : linearMap (dT).hom (linearMap (dT).inv x) = x := by
      simpa only [linearMap_comp, LinearMap.comp_apply, linearMap_id, LinearMap.id_apply]
        using LinearMap.congr_fun (congrArg linearMap (dT).inv_hom_id) x
    have hforward : linearMap (dT).hom (linearMap (dT).inv x) =
        linearMap (dT).inv x := by with_unfolding_all rfl
    exact hforward.symm.trans hcancel
  exact (Q.compactBottomLayerIncomingAdjoint_trace D hD hDfin S hS hSfin hC hB
    j₀ hj₀ Z T hreal φ bZ bT hbT β q hadj
      (chainSum s w z t₀)).trans
    (contract_assoc_sum (D := ⋀[ℂ]^Q.degree (N)) (E := Z.V) (F := T.V)
      (Adj bT hbT β)
      (fun w₀ z₀ ↦ linearMap (finiteInvariantHermitianDualIso T (γK) hC (hK) bT hbT).inv
        (linearMap (Coeff β) (Gen w₀ z₀)))
      (Q.compactBottomLayerIncomingAdjoint_tmul D hD hDfin S hS hSfin hC hB
        j₀ hj₀ Z T hreal bT hbT β)
      (linearMap (dT).inv) hinv s w z t₀)

end ClassicalFPP.ProperThetaStableParabolic

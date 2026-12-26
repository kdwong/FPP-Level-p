import ClassicalFPP.SectionFiveExchangeAmbientParabolic

/-! The normalized adjacent exchange and its Casimir transition in arbitrary rank. -/

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicResidualOrdinarySymmetricCoefficient
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ) (e : Fin 2 ↪ Fin s)
private local instance (r t : ℕ) : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance (r t : ℕ) : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r)))

section NormalizedCoefficient

local notation "d₀" => quaternionicResidualRegularParameters s
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d₀
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "χ" lam:max x:max => quaternionicResidualOrdinaryStandardParameters s m lam x
local notation "W" lam:max x:max => pairCharacterTwist (χ lam x) ((N).inflationFunctor.obj (Z lam))
local notation "Coord" => quaternionicResidualOrdinaryCompactCoordinates s m d₀
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance

-- Both actions are compared through their evaluation theorems.
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
  OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "S" lam:max x:max => (((N).parameterFunctor (χ lam x) (P).preservesBracket).obj (Z lam))
local notation "ev" lam:max x:max => (N).parameterEvaluation (P).preservesBracket (χ lam x) (Z lam)

/-- The actual original standard module carries the restricted exchange
action along the constructed ambient inclusion. -/
def exchangeAmbientRestrictedStandardAction (lam : Weight s) (x : Fin s → ℝ) :
    exchangeMatrix (Fin 2) →ₗ⁅ℂ⁆ Module.End ℂ (S lam x).V :=
  (S lam x).action.comp (exchangeAmbientLieHom s m e)

/-- The original normalized evaluation intertwines the embedded upper
exchange parabolic, by the existing normalized induction identity. -/
theorem exchangeAmbientEvaluation_parabolic
    (horder : Antitone (fun i ↦ d₀ (e i))) (lam : Weight s) (x : Fin s → ℝ)
    (X : exchangeUpperParabolic) (w : (S lam x).V) :
    (ev lam x) (exchangeAmbientRestrictedStandardAction s m e lam x X.val w) =
      exchangeAmbientNormalizedInducingAction s m e horder lam x X ((ev lam x) w) := by
  let Y := exchangeAmbientNormalizedParabolicHom s m e horder X
  change (ev lam x) ((S lam x).action Y.val w) = (W lam x).action Y ((ev lam x) w)
  exact ((N).parameterEvaluation_action (P).preservesBracket (χ lam x) (Z lam) Y w).trans
    ((N).parameterFibre_action (χ lam x) (Z lam) Y ((ev lam x) w)).symm

/-- The original standard module maps to the actual exchange coinduction
through the established adjunction. No comparison map is assumed. -/
def exchangeAmbientToLocalCoinduction
    (horder : Antitone (fun i ↦ d₀ (e i))) (lam : Weight s) (x : Fin s → ℝ) :
    (S lam x).V →ₗ[ℂ] envelopingCoinduced exchangeUpperParabolic
      (exchangeAmbientNormalizedInducingAction s m e horder lam x) :=
  EnvelopingCoinduction.lift exchangeUpperParabolic
    (exchangeAmbientNormalizedInducingAction s m e horder lam x)
    (exchangeAmbientRestrictedStandardAction s m e lam x) (ev lam x)
    (exchangeAmbientEvaluation_parabolic s m e horder lam x)

theorem exchangeAmbientToLocalCoinduction_evaluation
    (horder : Antitone (fun i ↦ d₀ (e i))) (lam : Weight s) (x : Fin s → ℝ)
    (w : (S lam x).V) :
    EnvelopingCoinduction.counit exchangeUpperParabolic
      (exchangeAmbientNormalizedInducingAction s m e horder lam x)
      (exchangeAmbientToLocalCoinduction s m e horder lam x w) = (ev lam x) w := by
  unfold exchangeAmbientToLocalCoinduction
  exact EnvelopingCoinduction.counit_lift exchangeUpperParabolic
    (exchangeAmbientNormalizedInducingAction s m e horder lam x)
    (exchangeAmbientRestrictedStandardAction s m e lam x) (ev lam x)
    (exchangeAmbientEvaluation_parabolic s m e horder lam x) w

theorem exchangeAmbientToLocalCoinduction_action
    (horder : Antitone (fun i ↦ d₀ (e i))) (lam : Weight s) (x : Fin s → ℝ)
    (Y : exchangeMatrix (Fin 2)) (w : (S lam x).V) :
    exchangeAmbientToLocalCoinduction s m e horder lam x
        (exchangeAmbientRestrictedStandardAction s m e lam x Y w) =
      EnvelopingCoinduction.action exchangeUpperParabolic
        (exchangeAmbientNormalizedInducingAction s m e horder lam x) Y
        (exchangeAmbientToLocalCoinduction s m e horder lam x w) := by
  unfold exchangeAmbientToLocalCoinduction
  exact EnvelopingCoinduction.lift_intertwines exchangeUpperParabolic
    (exchangeAmbientNormalizedInducingAction s m e horder lam x)
    (exchangeAmbientRestrictedStandardAction s m e lam x) (ev lam x)
    (exchangeAmbientEvaluation_parabolic s m e horder lam x) Y w

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
local notation "p" => exchangeNoncompact (Fin 2)

def exchangeAmbientEvaluatedAction (lam : Weight s) (x : Fin s → ℝ)
    (j : U →ₗ[ℂ] (S lam x).V) : (p ⊗[ℂ] U) →ₗ[ℂ] (Z lam).V :=
  (ev lam x).comp ((TensorProduct.lift
    (exchangeAmbientRestrictedStandardAction s m e lam x).toLinearMap).comp
      (TensorProduct.map (p).incl.toLinearMap j))

theorem exchangeAmbientToLocalCoinduction_evaluated_action
    [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
    (horder : Antitone (fun i ↦ d₀ (e i))) (lam : Weight s) (x : Fin s → ℝ)
    (j : U →ₗ[ℂ] (S lam x).V) :
    exchangeCoinducedEvaluatedAction
        (exchangeAmbientNormalizedInducingAction s m e horder lam x)
        ((exchangeAmbientToLocalCoinduction s m e horder lam x).comp j) =
      exchangeAmbientEvaluatedAction s m e lam x j := by
  apply TensorProduct.ext'
  intro Y u
  rw [exchangeCoinducedEvaluatedAction_tmul]
  simp only [exchangeAmbientEvaluatedAction, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, LieHom.coe_toLinearMap, LieSubmodule.incl_apply]
  exact (congrArg (EnvelopingCoinduction.counit exchangeUpperParabolic
    (exchangeAmbientNormalizedInducingAction s m e horder lam x))
      (exchangeAmbientToLocalCoinduction_action s m e horder lam x Y.val (j u)).symm).trans
        (exchangeAmbientToLocalCoinduction_evaluation s m e horder lam x
          (exchangeAmbientRestrictedStandardAction s m e lam x Y.val (j u)))

set_option maxHeartbeats 800000 in
/-- The original adjacent exchange transition in arbitrary ambient
rank. The scalar follows from the existing coinduced Casimir theorem;
the normalized split and radical actions have already been constructed. -/
theorem exchangeAmbientEvaluatedAction_transition
    [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
    (hadj : (e 0).val = (e 1).val + 1) (lam : Weight s) (x : Fin s → ℝ)
    (cU cT : ℂ) (j : U →ₗ[ℂ] (S lam x).V)
    (hK : ∀ (X : exchangeLie) (u : U),
      exchangeAmbientRestrictedStandardAction s m e lam x X.val (j u) = j ⁅X, u⁆)
    (hU : ∀ u : U, exchangeCompactCasimir u = cU • u)
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    (i : T →ₗ⁅ℂ,exchangeLie⁆ (p ⊗[ℂ] U))
    (hT : ∀ t : T, exchangeCompactCasimir t = cT • t) (t : T) :
    exchangeAmbientEvaluatedAction s m e lam x j (i t) =
      ((x (e 0) : ℂ) - (x (e 1) : ℂ) + (cT - cU) / 2) •
        exchangeTraceCoefficient ((ev lam x).comp j) (i t) := by
  have horder : StrictAnti (fun i ↦ d₀ (e i)) := by
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    subst a
    subst b
    change ((e 1).val : ℝ) + 1 < ((e 0).val : ℝ) + 1
    have hij : ((e 1).val : ℝ) < ((e 0).val : ℝ) := by
      exact_mod_cast (show (e 1).val < (e 0).val by omega)
    exact add_lt_add_of_lt_of_le hij le_rfl
  let D := exchangeAmbientNormalizedInducingAction s m e horder.antitone lam x
  let j' := (exchangeAmbientToLocalCoinduction s m e horder.antitone lam x).comp j
  have hK' (X : exchangeLie) (u : U) :
      EnvelopingCoinduction.action exchangeUpperParabolic D X.val (j' u) = j' ⁅X, u⁆ := by
    change EnvelopingCoinduction.action exchangeUpperParabolic D X.val
        (exchangeAmbientToLocalCoinduction s m e horder.antitone lam x (j u)) = _
    exact (exchangeAmbientToLocalCoinduction_action s m e horder.antitone lam x
      X.val (j u)).symm.trans
        (congrArg (exchangeAmbientToLocalCoinduction s m e horder.antitone lam x) (hK X u))
  have he : (EnvelopingCoinduction.counit exchangeUpperParabolic D).comp j' =
      (ev lam x).comp j := by
    apply LinearMap.ext
    intro u
    exact exchangeAmbientToLocalCoinduction_evaluation s m e horder.antitone lam x (j u)
  have h := exchangeCoinducedEvaluatedAction_transition D
    ((x (e 0) : ℂ) - (x (e 1) : ℂ)) cU cT
    (exchangeAmbientNormalizedInducingAction_adjacent_split s m e horder.antitone hadj lam x)
    (exchangeAmbientNormalizedInducingAction_nil s m e horder lam x) j' hK' hU i hT t
  exact (LinearMap.congr_fun
    (exchangeAmbientToLocalCoinduction_evaluated_action s m e horder.antitone lam x j)
      (i t)).symm.trans
        (h.trans (congrArg (fun F : U →ₗ[ℂ] (Z lam).V ↦
          ((x (e 0) : ℂ) - (x (e 1) : ℂ) + (cT - cU) / 2) •
            exchangeTraceCoefficient F (i t)) he))

end NormalizedCoefficient

end ClassicalFPP.SectionFive

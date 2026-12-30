import AlgebraicFPP.Symplectic.RestrictedParameterLift
import AlgebraicFPP.Symplectic.RestrictedParameterAction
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

private theorem restricted_exchange_evaluation
    {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
    [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} M)
    (i : exchangeMatrix (Fin 2) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀))
    (k : exchangeUpperParabolic →ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hk : ∀ X, (k X).val = i X.val)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule exchangeLie V] [LieModule ℂ exchangeLie V]
    (f : V →ₗ[ℂ] (P.ordinaryMember M N χ Z).V) :
    let d : exchangeUpperParabolic →ₗ⁅ℂ⁆ Module.End ℂ Z.V :=
      (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action.comp k
    let T := P.restrictedInductionLift M N χ Z exchangeUpperParabolic i k hk
    let π := (P.ordinaryMember M N χ Z).action.comp i
    exchangeCoinducedEvaluatedAction d (T.comp f) =
      (N.parameterEvaluation P.preservesBracket χ Z).comp
        ((TensorProduct.lift π.toLinearMap).comp
          (TensorProduct.map (exchangeNoncompact (Fin 2)).incl.toLinearMap f)) := by
  intro d T π
  apply TensorProduct.ext'
  intro Y v
  exact (congrArg (EnvelopingCoinduction.counit exchangeUpperParabolic d)
    (P.restrictedInductionLift_action M N χ Z exchangeUpperParabolic i k hk Y.val (f v)).symm).trans
    (P.restrictedInductionLift_counit M N χ Z exchangeUpperParabolic i k hk (π Y.val (f v)))

set_option maxHeartbeats 880000 in
private theorem restricted_exchange_transition
    {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
    [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} M)
    (i : exchangeMatrix (Fin 2) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀))
    (k : exchangeUpperParabolic →ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hk : ∀ X, (k X).val = i X.val)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
    (r cU cT : ℂ)
    (hD : ∀ z : Z.V,
      (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action (k exchangeUpperSplit) z =
        (2 * (r + 2)) • z)
    (hN : ∀ X : exchangeUpperNilradical, ∀ z : Z.V,
      (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action
        (k (LieSubalgebra.inclusion exchangeUpperNilradical_le X)) z = 0)
    (j : U →ₗ[ℂ] (P.ordinaryMember M N χ Z).V)
    (hK : ∀ (X : exchangeLie) (u : U),
      (P.ordinaryMember M N χ Z).action (i X.val) (j u) = j ⁅X, u⁆)
    (hU : ∀ u : U, exchangeCompactCasimir u = cU • u)
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    (b : T →ₗ⁅ℂ,exchangeLie⁆ (exchangeNoncompact (Fin 2) ⊗[ℂ] U))
    (hT : ∀ t : T, exchangeCompactCasimir t = cT • t) (t : T) :
    let π := (P.ordinaryMember M N χ Z).action.comp i
    let ev := N.parameterEvaluation P.preservesBracket χ Z
    ev ((TensorProduct.lift π.toLinearMap)
      (TensorProduct.map (exchangeNoncompact (Fin 2)).incl.toLinearMap j (b t))) =
      (r + (cT - cU) / 2) • exchangeTraceCoefficient (ev.comp j) (b t) := by
  intro π ev
  let D := (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action.comp k
  let L := P.restrictedInductionLift M N χ Z exchangeUpperParabolic i k hk
  have hK' (X : exchangeLie) (u : U) :
      EnvelopingCoinduction.action exchangeUpperParabolic D X.val (L.comp j u) =
        L.comp j ⁅X,u⁆ :=
    (P.restrictedInductionLift_action M N χ Z exchangeUpperParabolic i k hk X.val (j u)).symm.trans
      (congrArg L (hK X u))
  have he : (EnvelopingCoinduction.counit exchangeUpperParabolic D).comp (L.comp j) =
      ev.comp j := LinearMap.ext fun u ↦
    P.restrictedInductionLift_counit M N χ Z exchangeUpperParabolic i k hk (j u)
  have hh := exchangeCoinducedEvaluatedAction_transition D r cU cT hD hN
    (L.comp j) hK' hU b hT t
  exact (LinearMap.congr_fun (restricted_exchange_evaluation P M N χ Z i k hk j) (b t)).symm.trans
    (hh.trans (congrArg (fun F : U →ₗ[ℂ] Z.V ↦
      (r + (cT - cU) / 2) • exchangeTraceCoefficient F (b t)) he))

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
private local instance : (quaternionicResidualOrdinaryLeviPair s m d₀).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d₀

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
abbrev exchangeAmbientEvaluation_parabolic
    (horder : Antitone (fun i ↦ d₀ (e i))) (lam : Weight s) (x : Fin s → ℝ) :=
  (P).restricted_parameter_action (quaternionicResidualOrdinaryLeviPair s m d₀)
    (N) (χ lam x) (Z lam) exchangeUpperParabolic (exchangeAmbientLieHom s m e)
    (exchangeAmbientNormalizedParabolicHom s m e horder)
    (exchangeAmbientNormalizedParabolicHom_val s m e horder)

/-- The original standard module maps to the actual exchange coinduction
through the established adjunction. No comparison map is assumed. -/
abbrev exchangeAmbientToLocalCoinduction
    (horder : Antitone (fun i ↦ d₀ (e i))) (lam : Weight s) (x : Fin s → ℝ) :=
  (P).restrictedInductionLift (quaternionicResidualOrdinaryLeviPair s m d₀)
    (N) (χ lam x) (Z lam) exchangeUpperParabolic (exchangeAmbientLieHom s m e)
    (exchangeAmbientNormalizedParabolicHom s m e horder)
    (exchangeAmbientNormalizedParabolicHom_val s m e horder)

abbrev exchangeAmbientToLocalCoinduction_evaluation
    (horder : Antitone (fun i ↦ d₀ (e i))) (lam : Weight s) (x : Fin s → ℝ) :=
  (P).restrictedInductionLift_counit (quaternionicResidualOrdinaryLeviPair s m d₀)
    (N) (χ lam x) (Z lam) exchangeUpperParabolic (exchangeAmbientLieHom s m e)
    (exchangeAmbientNormalizedParabolicHom s m e horder)
    (exchangeAmbientNormalizedParabolicHom_val s m e horder)

abbrev exchangeAmbientToLocalCoinduction_action
    (horder : Antitone (fun i ↦ d₀ (e i))) (lam : Weight s) (x : Fin s → ℝ) :=
  (P).restrictedInductionLift_action (quaternionicResidualOrdinaryLeviPair s m d₀)
    (N) (χ lam x) (Z lam) exchangeUpperParabolic (exchangeAmbientLieHom s m e)
    (exchangeAmbientNormalizedParabolicHom s m e horder)
    (exchangeAmbientNormalizedParabolicHom_val s m e horder)

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
local notation "p" => exchangeNoncompact (Fin 2)

def exchangeAmbientEvaluatedAction (lam : Weight s) (x : Fin s → ℝ)
    (j : U →ₗ[ℂ] (S lam x).V) : (p ⊗[ℂ] U) →ₗ[ℂ] (Z lam).V :=
  (ev lam x).comp ((TensorProduct.lift
    (exchangeAmbientRestrictedStandardAction s m e lam x).toLinearMap).comp
      (TensorProduct.map (p).incl.toLinearMap j))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option allowUnsafeReducibility true in
attribute [local reducible] exchangeAmbientEvaluatedAction exchangeAmbientRestrictedStandardAction

abbrev exchangeAmbientToLocalCoinduction_evaluated_action
    [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
    (horder : Antitone (fun i ↦ d₀ (e i))) (lam : Weight s) (x : Fin s → ℝ)
    (j : U →ₗ[ℂ] (S lam x).V) :=
  restricted_exchange_evaluation (P) (quaternionicResidualOrdinaryLeviPair s m d₀)
    (N) (χ lam x) (Z lam) (exchangeAmbientLieHom s m e)
    (exchangeAmbientNormalizedParabolicHom s m e horder)
    (exchangeAmbientNormalizedParabolicHom_val s m e horder) j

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
  exact restricted_exchange_transition (P) (quaternionicResidualOrdinaryLeviPair s m d₀)
    (N) (χ lam x) (Z lam) (exchangeAmbientLieHom s m e)
    (exchangeAmbientNormalizedParabolicHom s m e horder.antitone)
    (exchangeAmbientNormalizedParabolicHom_val s m e horder.antitone)
    ((x (e 0) : ℂ) - (x (e 1) : ℂ)) cU cT
    (exchangeAmbientNormalizedInducingAction_adjacent_split s m e horder.antitone hadj lam x)
    (exchangeAmbientNormalizedInducingAction_nil s m e horder lam x) j hK hU i hT t

end NormalizedCoefficient

end ClassicalFPP.SectionFive

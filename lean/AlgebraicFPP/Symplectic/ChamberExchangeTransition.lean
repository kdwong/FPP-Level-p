import ClassicalFPP.SectionFiveExchangeAmbientCore
import AlgebraicFPP.Symplectic.ChamberExchangeActionLaw

/-! The exchange coefficient after a linear change of the inducing fibre. -/

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Chamber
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

local notation "p₂" => exchangeNoncompact (Fin 2)

theorem evaluated_transition {U W : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
    (hadj : (e 0).val = (e 1).val + 1) (lam : Weight s) (x : Fin s → ℝ)
    (cU cT : ℂ) (j : U →ₗ[ℂ] (S lam x).V) (E : (Z lam).V →ₗ[ℂ] W)
    (hK : ∀ (X : exchangeLie) (u : U),
      exchangeAmbientRestrictedStandardAction s m e lam x X.val (j u) = j ⁅X, u⁆)
    (hU : ∀ u : U, exchangeCompactCasimir u = cU • u)
    {T : Type} [AddCommGroup T] [Module ℂ T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    (i : T →ₗ⁅ℂ,exchangeLie⁆ (p₂ ⊗[ℂ] U))
    (hT : ∀ t : T, exchangeCompactCasimir t = cT • t) (t : T) :
    (E.comp (ev lam x)) (exchangeEvaluationTensor
      (exchangeAmbientRestrictedStandardAction s m e lam x) j (i t)) =
      ((x (e 0) : ℂ) - (x (e 1) : ℂ) + (cT - cU) / 2) •
        exchangeTraceCoefficient ((E.comp (ev lam x)).comp j) (i t) :=
  trace_transport ((ev lam x).comp j) E _ (i t)
    (exchangeAmbientEvaluatedAction s m e lam x j (i t))
    (exchangeAmbientEvaluatedAction_transition s m e hadj lam x cU cT j hK hU i hT t)

end NormalizedCoefficient

end ClassicalFPP.SectionFive.Chamber

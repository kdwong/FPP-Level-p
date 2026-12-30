import ClassicalFPP.SectionFiveExchangeAmbientCore

/-! The adjacent exchange transition on rational compact maps. -/

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicResidualOrdinarySymmetricCoefficient
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  quaternionicLieCentralizerHopfIdeal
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

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "S" lam:max x:max => (((N).parameterFunctor (χ lam x) (P).preservesBracket).obj (Z lam))
local notation "ev" lam:max x:max => (N).parameterEvaluation (P).preservesBracket (χ lam x) (Z lam)

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
local notation "p" => exchangeNoncompact (Fin 2)

section OriginalCompactSource

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V)

/-- The adjacent Casimir transition for an actual original rational
compact map and one of its compact constituents. The compact relation
is obtained by differentiation through the constructed tangent. -/
theorem exchangeAmbientOriginalMap_transition
    [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
    (hadj : (e 0).val = (e 1).val + 1) (lam : Weight s) (x : Fin s → ℝ)
    (cU cT : ℂ)
    (j : letI := c; letI := (S lam x).coaction; TauCeti.Comodule.Hom ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V (S lam x).V)
    (iU : letI : LieRingModule exchangeLie V :=
            LieRingModule.compLieHom V (exchangeAmbientCompactAction s m e c)
          letI : LieModule ℂ exchangeLie V :=
            LieModule.compLieHom V (exchangeAmbientCompactAction s m e c)
          U →ₗ⁅ℂ,exchangeLie⁆ V) (hU : ∀ u : U, exchangeCompactCasimir u = cU • u)
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    (iT : T →ₗ⁅ℂ,exchangeLie⁆ (p ⊗[ℂ] U))
    (hT : ∀ t : T, exchangeCompactCasimir t = cT • t) (t : T) :
    letI := c
    letI := (S lam x).coaction
    letI : LieRingModule exchangeLie V :=
      LieRingModule.compLieHom V (exchangeAmbientCompactAction s m e c)
    letI : LieModule ℂ exchangeLie V :=
      LieModule.compLieHom V (exchangeAmbientCompactAction s m e c)
    exchangeAmbientEvaluatedAction s m e lam x (j.toLinearMap.comp iU.toLinearMap) (iT t) =
      ((x (e 0) : ℂ) - (x (e 1) : ℂ) + (cT - cU) / 2) •
        exchangeTraceCoefficient ((ev lam x).comp (j.toLinearMap.comp iU.toLinearMap)) (iT t) := by
  letI := c
  letI := (S lam x).coaction
  letI : LieRingModule exchangeLie V :=
    LieRingModule.compLieHom V (exchangeAmbientCompactAction s m e c)
  letI : LieModule ℂ exchangeLie V :=
    LieModule.compLieHom V (exchangeAmbientCompactAction s m e c)
  apply exchangeAmbientEvaluatedAction_transition s m e hadj lam x cU cT
    (j.toLinearMap.comp iU.toLinearMap) ?_ hU iT hT t
  intro X u
  change (S lam x).action (exchangeAmbientLieHom s m e X.val) (j (iU u)) = j (iU ⁅X, u⁆)
  exact (exchangeAmbientCompactMap_intertwines s m e (S lam x) j X (iU u)).trans
    (congrArg j (iU.map_lie X u).symm)

end OriginalCompactSource

end NormalizedCoefficient

end ClassicalFPP.SectionFive

import AlgebraicFPP.Symplectic.RestrictedParameterLift
import AlgebraicFPP.Symplectic.RestrictedSpectralRelation
import AlgebraicFPP.Symplectic.RestrictedParameterAction
import ClassicalFPP.SectionFiveQuaternionicFirstEndParabolic

/-! Evaluation of the restricted standard representation on the first quaternionic line. -/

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
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient TauCeti.GeneralLinear.coordinateHopfAlgebra
variable (n m : ℕ)
local notation "s" => n + 1
private abbrev firstEndAmbientLie (r t : ℕ) := ℂ ⊗[ℝ] quaternionicSymplecticRealLie
  (signaturePlaneSign (Fin (r + t)) (Fin r))
local notation "g" => firstEndAmbientLie

private local instance (r t : ℕ) : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance (r t : ℕ) : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ (g r t) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r)))

local notation "f" => quaternionicFirstEndLieHom n m

section NormalizedEnd

set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
local notation "d₀" => quaternionicResidualRegularParameters s
local notation "d₁" => quaternionicResidualRegularParameters 1
local notation "q₁" => quaternionicResidualOrdinaryParabolic 1 m d₁
local notation "H₁" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m ![1]
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d₀
local notation "Coord" => quaternionicResidualOrdinaryCompactCoordinates s m d₀
local notation "Coeff" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "χ" lam:max x:max => quaternionicResidualOrdinaryStandardParameters s m lam x
local notation "W" lam:max x:max => pairCharacterTwist (χ lam x) ((N).inflationFunctor.obj (Coeff lam))
local notation "S" lam:max x:max => quaternionicResidualOrdinaryStandardModule s m lam x
local notation "ev" lam:max x:max => (N).parameterEvaluation (P).preservesBracket (χ lam x) (Coeff lam)
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d₀).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d₀

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
  OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

def quaternionicFirstEndRestrictedStandardAction (lam : Weight s) (x : Fin s → ℝ) :
    g 1 m →ₗ⁅ℂ⁆ Module.End ℂ (S lam x).V := (S lam x).action.comp (f)

abbrev quaternionicFirstEndEvaluation_parabolic (lam : Weight s) (x : Fin s → ℝ) :=
  (P).restricted_parameter_action (quaternionicResidualOrdinaryLeviPair s m d₀)
    (N) (χ lam x) (Coeff lam) q₁ (f)
    (quaternionicFirstEndNormalizedParabolicHom n m)
    (quaternionicFirstEndNormalizedParabolicHom_val n m)

/-- The actual original full standard module maps to end coinduction
by the established adjunction, preserving the original evaluation. -/
abbrev quaternionicFirstEndToCoinduction (lam : Weight s) (x : Fin s → ℝ) :=
  (P).restrictedInductionLift (quaternionicResidualOrdinaryLeviPair s m d₀)
    (N) (χ lam x) (Coeff lam) q₁ (f)
    (quaternionicFirstEndNormalizedParabolicHom n m)
    (quaternionicFirstEndNormalizedParabolicHom_val n m)

abbrev quaternionicFirstEndToCoinduction_evaluation (lam : Weight s) (x : Fin s → ℝ) :=
  (P).restrictedInductionLift_counit (quaternionicResidualOrdinaryLeviPair s m d₀)
    (N) (χ lam x) (Coeff lam) q₁ (f)
    (quaternionicFirstEndNormalizedParabolicHom n m)
    (quaternionicFirstEndNormalizedParabolicHom_val n m)

abbrev quaternionicFirstEndToCoinduction_action (lam : Weight s) (x : Fin s → ℝ) :=
  (P).restrictedInductionLift_action (quaternionicResidualOrdinaryLeviPair s m d₀)
    (N) (χ lam x) (Coeff lam) q₁ (f)
    (quaternionicFirstEndNormalizedParabolicHom n m)
    (quaternionicFirstEndNormalizedParabolicHom_val n m)

private theorem first_end_eigen_radical (r : ℝ) (hr : 0 < r)
    (U : g 1 m) (hU : ⁅H₁, U⁆ = (r : ℂ) • U) :
    U ∈ quaternionicResidualOrdinaryRadical 1 m d₁ := by
  have hd : d₁ = ![1] := by
    ext i
    fin_cases i
    norm_num [quaternionicResidualRegularParameters]
  change U ∈ (quaternionicResidualOrdinaryRadical 1 m d₁).toSubmodule
  rw [quaternionicResidualOrdinaryRadical_eigenspaces]
  apply Submodule.mem_iSup_of_mem r
  apply Submodule.mem_iSup_of_mem hr
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m d₁, U⁆ = _
  simpa only [hd] using hU

/-- Positive radical vanishing on an end eigenspace determines the
corresponding evaluated noncompact action. -/
abbrev quaternionicFirstEndEvaluation_spectral_relation
    (lam : Weight s) (x : Fin s → ℝ) (r : ℝ) (hr : 0 < r) :=
  (P).restricted_spectral_relation (quaternionicResidualOrdinaryLeviPair s m d₀)
    (N) (χ lam x) (Coeff lam) q₁ (f)
    (quaternionicFirstEndNormalizedParabolicHom n m)
    (quaternionicFirstEndNormalizedParabolicHom_val n m) (H₁) r
    (fun U ↦ U ∈ quaternionicResidualOrdinaryRadical 1 m d₁)
    (first_end_eigen_radical m r hr)
    (fun _ hu ↦ quaternionicResidualOrdinaryRadical_le_parabolic 1 m d₁ hu)
    (quaternionicFirstEndNormalizedInducingAction_radical n m lam x)

end NormalizedEnd

end ClassicalFPP.SectionFive

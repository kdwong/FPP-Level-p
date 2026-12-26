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

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
  OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

def quaternionicFirstEndRestrictedStandardAction (lam : Weight s) (x : Fin s → ℝ) :
    g 1 m →ₗ⁅ℂ⁆ Module.End ℂ (S lam x).V := (S lam x).action.comp (f)

theorem quaternionicFirstEndEvaluation_parabolic (lam : Weight s) (x : Fin s → ℝ)
    (X : q₁) (w : (S lam x).V) :
    (ev lam x) (quaternionicFirstEndRestrictedStandardAction n m lam x X.val w) =
      quaternionicFirstEndNormalizedInducingAction n m lam x X ((ev lam x) w) := by
  let Y := quaternionicFirstEndNormalizedParabolicHom n m X
  change (ev lam x) ((S lam x).action Y.val w) = (W lam x).action Y ((ev lam x) w)
  exact ((N).parameterEvaluation_action (P).preservesBracket (χ lam x) (Coeff lam) Y w).trans
    ((N).parameterFibre_action (χ lam x) (Coeff lam) Y ((ev lam x) w)).symm

/-- The actual original full standard module maps to end coinduction
by the established adjunction, preserving the original evaluation. -/
def quaternionicFirstEndToCoinduction (lam : Weight s) (x : Fin s → ℝ) :
    (S lam x).V →ₗ[ℂ] envelopingCoinduced q₁
      (quaternionicFirstEndNormalizedInducingAction n m lam x) :=
  EnvelopingCoinduction.lift q₁ (quaternionicFirstEndNormalizedInducingAction n m lam x)
    (quaternionicFirstEndRestrictedStandardAction n m lam x) (ev lam x)
    (quaternionicFirstEndEvaluation_parabolic n m lam x)

theorem quaternionicFirstEndToCoinduction_evaluation (lam : Weight s) (x : Fin s → ℝ)
    (w : (S lam x).V) :
    EnvelopingCoinduction.counit q₁ (quaternionicFirstEndNormalizedInducingAction n m lam x)
        (quaternionicFirstEndToCoinduction n m lam x w) = (ev lam x) w := by
  unfold quaternionicFirstEndToCoinduction
  exact EnvelopingCoinduction.counit_lift q₁ (quaternionicFirstEndNormalizedInducingAction n m lam x)
    (quaternionicFirstEndRestrictedStandardAction n m lam x) (ev lam x)
    (quaternionicFirstEndEvaluation_parabolic n m lam x) w

theorem quaternionicFirstEndToCoinduction_action (lam : Weight s) (x : Fin s → ℝ)
    (X : g 1 m) (w : (S lam x).V) :
    quaternionicFirstEndToCoinduction n m lam x
        (quaternionicFirstEndRestrictedStandardAction n m lam x X w) =
      EnvelopingCoinduction.action q₁ (quaternionicFirstEndNormalizedInducingAction n m lam x) X
        (quaternionicFirstEndToCoinduction n m lam x w) := by
  unfold quaternionicFirstEndToCoinduction
  exact EnvelopingCoinduction.lift_intertwines q₁ (quaternionicFirstEndNormalizedInducingAction n m lam x)
    (quaternionicFirstEndRestrictedStandardAction n m lam x) (ev lam x)
    (quaternionicFirstEndEvaluation_parabolic n m lam x) X w

set_option maxHeartbeats 750000 in
/-- On a component on which the square of the end split adjoint action
is multiplication by r squared, positive-radical vanishing determines the
evaluated noncompact action from its bracket with the split element. -/
theorem quaternionicFirstEndEvaluation_spectral_relation
    (lam : Weight s) (x : Fin s → ℝ) (r : ℝ) (hr : 0 < r)
    (Y : g 1 m) (hY : ⁅H₁, ⁅H₁, Y⁆⁆ = (r : ℂ) ^ 2 • Y)
    (w : (S lam x).V) :
    (r : ℂ) • (ev lam x) ((S lam x).action ((f) Y) w) +
        (ev lam x) ((S lam x).action ((f) ⁅H₁, Y⁆) w) = 0 := by
  let U : g 1 m := (r : ℂ) • Y + ⁅H₁, Y⁆
  have eigen {V : Type} [AddCommGroup V] [Module ℂ V] (D : Module.End ℂ V)
      (v : V) (hv : D (D v) = (r : ℂ) ^ 2 • v) :
      D ((r : ℂ) • v + D v) = (r : ℂ) • ((r : ℂ) • v + D v) := by
    rw [map_add, map_smul, hv, smul_add, smul_smul, pow_two, add_comm]
  have hU : ⁅H₁, U⁆ = (r : ℂ) • U := eigen (LieAlgebra.ad ℂ (g 1 m) H₁) Y hY
  have hd : d₁ = ![1] := by
    ext i
    fin_cases i
    norm_num [quaternionicResidualRegularParameters]
  have hrad : U ∈ quaternionicResidualOrdinaryRadical 1 m d₁ := by
    change U ∈ (quaternionicResidualOrdinaryRadical 1 m d₁).toSubmodule
    rw [quaternionicResidualOrdinaryRadical_eigenspaces]
    apply Submodule.mem_iSup_of_mem r
    apply Submodule.mem_iSup_of_mem hr
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m d₁, U⁆ = _
    simpa only [hd] using hU
  let qU : q₁ := ⟨U, quaternionicResidualOrdinaryRadical_le_parabolic 1 m d₁ hrad⟩
  have he : (ev lam x) ((S lam x).action ((f) U) w) = 0 :=
    (quaternionicFirstEndEvaluation_parabolic n m lam x qU w).trans
      (quaternionicFirstEndNormalizedInducingAction_radical n m lam x qU hrad ((ev lam x) w))
  let ε : (S lam x).V →ₗ[ℂ] (Coeff lam).V := ev lam x
  let Φ : g 1 m →ₗ[ℂ] (Coeff lam).V :=
    ε.comp ((quaternionicFirstEndRestrictedStandardAction n m lam x).toLinearMap.flip w)
  have linear {V V₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₂] [Module ℂ V₂]
      (A : V →ₗ[ℂ] V₂) (c : ℂ) (u v : V) (h : A (c • u + v) = 0) :
      c • A u + A v = 0 := by
    rwa [map_add, map_smul] at h
  exact linear Φ (r : ℂ) Y ⁅H₁, Y⁆ he

end NormalizedEnd

end ClassicalFPP.SectionFive

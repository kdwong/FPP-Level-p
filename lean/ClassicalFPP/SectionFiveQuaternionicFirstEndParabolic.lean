import ClassicalFPP.SectionFiveQuaternionicFirstEndGeometry

/-! Restriction of normalized ordinary induction to the first quaternionic line. -/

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
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient TauCeti.GeneralLinear.coordinateHopfAlgebra

private theorem restriction_eigenvalue
    {L K V : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing K] [LieAlgebra ℂ K]
    [AddCommGroup V] [Module ℂ V] (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (f : K →ₗ⁅ℂ⁆ L)
    {X : K} {Y : L} (he : f X = Y) {a : ℂ} (hv : ∀ v, ρ Y v = a • v) (v : V) :
    (ρ.comp f) X v = a • v :=
  (congrArg (fun T ↦ ρ T v) he).trans (hv v)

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

private theorem firstEnd_regular_parameter : d₁ = ![d₀ 0] := by
  ext i
  fin_cases i
  rfl

/-- The original end parabolic maps into the actual normalized full
ordinary parabolic. The underlying ambient inclusion is unchanged. -/
def quaternionicFirstEndNormalizedParabolicHom : q₁ →ₗ⁅ℂ⁆ (N).parabolicData.parabolic where
  toLinearMap := ((f).toLinearMap.comp (q₁).incl.toLinearMap).codRestrict _ (by
    intro X
    exact quaternionicFirstEndLieHom_parabolic n m d₀ X.val
      (by simpa only [firstEnd_regular_parameter n] using X.property))
  map_lie' {X Y} := Subtype.ext ((f).map_lie X.val Y.val)

theorem quaternionicFirstEndNormalizedParabolicHom_val (X : q₁) :
    (quaternionicFirstEndNormalizedParabolicHom n m X).val = (f) X.val := rfl

theorem quaternionicFirstEndNormalizedParabolicHom_split :
    quaternionicFirstEndNormalizedParabolicHom n m
        (quaternionicResidualOrdinarySplitParabolicElement 1 m ![1]) =
      quaternionicResidualOrdinarySplitParabolicElement s m (Pi.single 0 1) := by
  apply Subtype.ext
  exact (quaternionicFirstEndNormalizedParabolicHom_val n m
      (quaternionicResidualOrdinarySplitParabolicElement 1 m ![1])).trans
    ((congrArg (f) (quaternionicResidualOrdinarySplitParabolicElement_val 1 m ![1])).trans
      ((quaternionicFirstEndLieHom_split n m).trans
        (quaternionicResidualOrdinarySplitParabolicElement_val s m (Pi.single 0 1)).symm))

/-- The actual normalized coefficient of the full datum, restricted to
the constructed end parabolic, with every inducing line retained. -/
def quaternionicFirstEndNormalizedInducingAction (lam : Weight s) (x : Fin s → ℝ) :
    q₁ →ₗ⁅ℂ⁆ Module.End ℂ (Coeff lam).V :=
  (W lam x).action.comp (quaternionicFirstEndNormalizedParabolicHom n m)

abbrev quaternionicFirstEndNormalizedInducingAction_split
    (lam : Weight s) (x : Fin s → ℝ) :=
  restriction_eigenvalue (W lam x).action (quaternionicFirstEndNormalizedParabolicHom n m)
    (quaternionicFirstEndNormalizedParabolicHom_split n m)
    (quaternionicResidualOrdinaryNormalizedFibre_first_end s m (Nat.succ_pos n) lam x)

-- Keep the normalized parabolic transparent through the split calculation.
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

abbrev quaternionicFirstEndNormalizedInducingAction_radical
    (lam : Weight s) (x : Fin s → ℝ) (X : q₁)
    (hX : X.val ∈ quaternionicResidualOrdinaryRadical 1 m d₁) :=
  quaternionicResidualOrdinaryNormalizedFibre_radical_zero s m d₀ (Coeff lam) (χ lam x)
    (quaternionicFirstEndNormalizedParabolicHom n m X)
    (quaternionicFirstEndLieHom_radical n m d₀ X.val
      (by simpa only [firstEnd_regular_parameter n] using hX))

end NormalizedEnd

end ClassicalFPP.SectionFive

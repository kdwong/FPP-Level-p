import ClassicalFPP.SectionFiveExchangeOriginalParabolic
import ClassicalFPP.SectionFiveQuaternionicOrdinarySplitFibre
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRadicalAction

/-! The original normalized inducing action on the exchange parabolic.

The local first plane is original line1 and the local second plane is
original line0, as required by the fixed regular grading. The inducing
action includes the original half-density and compensated character.
Draft awaiting its first examination.
-/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

local notation "d" => quaternionicResidualRegularParameters 2
local notation "ε" => signaturePlaneSign (Fin (2 + 0)) (Fin 2)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair (2 + 0) 2
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates 2 0 d
local notation "N" => quaternionicResidualOrdinaryNormalizedData 2 0 d
local notation "q₀" => quaternionicResidualOrdinaryParabolic 2 0 d
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient 2 0 lam
local notation "χ" lam:max x:max => quaternionicResidualOrdinaryStandardParameters 2 0 lam x
local notation "W" lam:max x:max => pairCharacterTwist (χ lam x) ((N).inflationFunctor.obj (Z lam))

private local instance : AddCommMonoid (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommMonoid
private local instance : AddCommGroup (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommGroup
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ g :=
  isKilling_complexification (L := quaternionicSymplecticRealLie ε)
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair 2 0 d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation 2 0 d

private theorem normalized_parabolic : (N).parabolicData.parabolic = q₀ := rfl

/-- The original matrix parabolic and the parabolic of the actual
normalized induction datum are the same Lie subalgebra. -/
def exchangeOriginalParabolicNormalizationEquiv : q₀ ≃ₗ⁅ℂ⁆ (N).parabolicData.parabolic :=
  LieEquiv.refl

/-- The prescribed exchange parabolic homomorphism into the actual
normalized ordinary datum, retaining its original ambient inclusion. -/
def exchangeOriginalNormalizedParabolicHom :
    exchangeUpperParabolic →ₗ⁅ℂ⁆ (N).parabolicData.parabolic :=
  exchangeOriginalParabolicNormalizationEquiv.toLieHom.comp exchangeOriginalRegularParabolicHom

theorem exchangeOriginalNormalizedParabolicHom_val (X : exchangeUpperParabolic) :
    (exchangeOriginalNormalizedParabolicHom X).val =
      exchangeOriginalLieHom (Equiv.swap (0 : Fin 2) 1) X.val := rfl

private theorem normalized_projection (X : q₀) :
    (N).parabolicData.projection (exchangeOriginalParabolicNormalizationEquiv X) =
      quaternionicResidualOrdinaryLeviProjection 2 0 d X := rfl

/-- The exchange split generator is the actual original split direction
with parameters(-1,+1) in the normalized ordinary parabolic. -/
theorem exchangeOriginalNormalizedParabolicHom_split :
    exchangeOriginalNormalizedParabolicHom exchangeUpperSplit =
      quaternionicResidualOrdinarySplitParabolicElement 2 0 ![-1, 1] := by
  have ht : exchangeOriginalSplitParameters (Equiv.swap (0 : Fin 2) 1) = ![-1, 1] := by
    funext i
    fin_cases i <;> norm_num [exchangeOriginalSplitParameters, Equiv.swap_apply_def]
  apply Subtype.ext
  change exchangeOriginalLieHom (Equiv.swap (0 : Fin 2) 1) exchangeDiagonal = _
  rw [exchangeOriginalLieHom_diagonal, ht, quaternionicResidualOrdinarySplitParabolicElement_val]

/-- Pullback of the actual original normalized inducing action along
the constructed exchange parabolic homomorphism. -/
def exchangeOriginalNormalizedInducingAction (lam : Weight 2) (x : Fin 2 → ℝ) :
    exchangeUpperParabolic →ₗ⁅ℂ⁆ Module.End ℂ (Z lam).V :=
  (W lam x).action.comp exchangeOriginalNormalizedParabolicHom

/-- The full actual normalized coefficient has the required split scalar,
with both its half-density and homogeneous compensation derived. -/
theorem exchangeOriginalNormalizedInducingAction_split
    (lam : Weight 2) (x : Fin 2 → ℝ) (z : (Z lam).V) :
    exchangeOriginalNormalizedInducingAction lam x exchangeUpperSplit z =
      (2 * ((x 1 : ℂ) - (x 0 : ℂ) + 2)) • z := by
  change (W lam x).action (exchangeOriginalNormalizedParabolicHom exchangeUpperSplit) z = _
  have ht : (Pi.single (1 : Fin 2) 1 : Fin 2 → ℝ) - Pi.single (0 : Fin 2) 1 = ![-1, 1] := by
    ext i
    fin_cases i <;> norm_num [Pi.single_apply]
  refine (congrArg (fun Y : (N).parabolicData.parabolic ↦ (W lam x).action Y z)
    exchangeOriginalNormalizedParabolicHom_split).trans ?_
  simpa only [ht] using
    quaternionicResidualOrdinaryNormalizedFibre_adjacent_split 2 0 lam x 0 1 rfl z

/-- The actual normalized coefficient is annihilated by the actual
upper exchange radical. Both the Levi projection and the two original
normalizing characters are included in this assertion. -/
theorem exchangeOriginalNormalizedInducingAction_nil
    (lam : Weight 2) (x : Fin 2 → ℝ) (Y : exchangeUpperNilradical) (z : (Z lam).V) :
    exchangeOriginalNormalizedInducingAction lam x
      (LieSubalgebra.inclusion exchangeUpperNilradical_le Y) z = 0 := by
  change (W lam x).action
    (exchangeOriginalNormalizedParabolicHom (LieSubalgebra.inclusion exchangeUpperNilradical_le Y)) z = 0
  apply quaternionicResidualOrdinaryNormalizedFibre_radical_zero 2 0 d (Z lam) (χ lam x)
  rw [exchangeOriginalNormalizedParabolicHom_val]
  exact exchangeOriginalLieHom_nil_mem_radical (Equiv.swap (0 : Fin 2) 1) d
    exchangeOriginalRegularOrder_strictAnti Y

end ClassicalFPP.SectionFive

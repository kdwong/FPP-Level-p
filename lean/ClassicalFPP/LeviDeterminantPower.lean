import ClassicalFPP.LowestTypeShiftedNorm
import ClassicalFPP.ParabolicDeterminantCharacter
import ClassicalFPP.PairTwistIrreducibility
import ClassicalFPP.SectionFourPairDeterminantCharacter
import ClassicalFPP.SectionFourParabolicTwistLowest
import ClassicalFPP.DeterminantTwistInfinitesimalCharacter

noncomputable section

set_option maxHeartbeats 200000

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "B₀" => D.weightForm

/-- The n-th power of the radical determinant as a character of the
actual Levi pair. -/
def radicalTranslationCharacter (n : ℕ) : PairCharacter Q.leviPair where
  value := ⟨Q.determinantCharacter ^ n, Q.determinantCharacter_groupLike.pow⟩
  differential :=
    { toLinearMap := (n : ℂ) • Q.determinantPairCharacter.differential.toLinearMap
      map_lie' := by
        intro x y
        change (n : ℂ) * Q.determinantPairCharacter.differential ⁅x, y⁆ =
          ⁅(n : ℂ) * Q.determinantPairCharacter.differential x,
            (n : ℂ) * Q.determinantPairCharacter.differential y⁆
        rw [LieHom.map_lie]
        simp only [Ring.lie_def, mul_comm, sub_self, mul_zero] }
  adjoint := by
    intro x
    change ((n : ℂ) • Q.determinantTrace).rTensor B (Q.leviPair.adjoint.coact x) =
      ((n : ℂ) • Q.determinantTrace) x ⊗ₜ[ℂ] (1 : B)
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      Q.determinantTrace_rational, TensorProduct.smul_tmul']
  tangent := by
    intro Y
    change (n : ℂ) * Q.determinantTrace (Q.leviPair.inclusion Y) =
      tangentFunctional B Y (Q.determinantCharacter ^ n)
    rw [Q.determinantTrace_tangent]
    exact (tangentFunctional_groupLike_pow Q.determinantPairCharacter.value Y n).symm

theorem radicalTranslationCharacter_weight (n : ℕ) :
    parabolicCharacterWeight C (radicalTranslationCharacter (Q := Q) n) =
      (2 * (n : ℝ)) • (Q.rhoU.comp C.includeCompact) := by
  apply LinearMap.ext
  intro H
  have he : Q.leviPair.inclusion (C.tangent H) =
      LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact H) := by
    apply Subtype.ext
    exact (C.tangent_eq H).trans (C.include_eq H).symm
  change (n : ℂ) * Q.determinantTrace (Q.leviPair.inclusion (C.tangent H)) =
    ((2 * (n : ℝ) : ℝ) : ℂ) * Q.rhoU (C.includeCompact H)
  rw [he, ← Q.leviRhoUCharacter_restrict]
  change (n : ℂ) * Q.determinantTrace (LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact H)) =
    ((2 * (n : ℝ) : ℝ) : ℂ) *
      ((1 / 2 : ℂ) * Q.determinantTrace (LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact H)))
  push_cast
  ring

/-- The chosen compact type and its highest weight translate on the
actual determinant-power twist. -/
theorem determinantPowerLevi_compactType_data (Z : Representations.{u} Q.leviPair)
    (n : ℕ) (τ : LeviCompactType B) (ξ : C.Weight) :
    let τₙ := characterTwistLeviType (radicalTranslationCharacter (Q := Q) n).value τ
    let ξₙ := ξ + (2 * (n : ℝ)) • (Q.rhoU.comp C.includeCompact)
    (τₙ.Occurs (Q.determinantPowerLevi Z n).coaction ↔ τ.Occurs Z.coaction) ∧
      (C.IsLeviHighestWeight τₙ ξₙ ↔ C.IsLeviHighestWeight τ ξ) := by
  let χ := radicalTranslationCharacter (Q := Q) n
  refine ⟨?_, ?_⟩
  · rw [Q.determinantPowerLevi_coaction]
    exact characterTwistLeviType_occurs_iff χ.value τ Z.coaction
  have he := parabolicCharacter_highestWeight_iff C C.compactPositive_le_parabolic χ τ ξ
  rw [show parabolicCharacterWeight C χ = (2 * (n : ℝ)) • (Q.rhoU.comp C.includeCompact)
    from C.radicalTranslationCharacter_weight n] at he
  exact he

/-- The determinant power preserves irreducibility. -/
theorem isIrreducible_determinantPowerLevi (Z : Representations.{u} Q.leviPair)
    (hZ : Z.IsIrreducible) (n : ℕ) : (Q.determinantPowerLevi Z n).IsIrreducible := by
  unfold ProperThetaStableParabolic.determinantPowerLevi
  exact Z.isIrreducible_twistCharacter hZ _ _ _ _ _ _

/-- Translating by the radical determinant preserves the ordinary
lowest compact Levi types, including every tie. -/
theorem determinantPowerLevi_lowest_iff
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (n : ℕ) (τ : LeviCompactType B) (ξ : C.Weight) :
    C.IsLeviLowest (Q.determinantPowerLevi Z n)
      (characterTwistLeviType (radicalTranslationCharacter (Q := Q) n).value τ)
      (ξ + (2 * (n : ℝ)) • (Q.rhoU.comp C.includeCompact)) ↔ C.IsLeviLowest Z τ ξ := by
  let χ := radicalTranslationCharacter (Q := Q) n
  have hcross (σ υ : LeviCompactType B) (ζ η : C.Weight)
      (hσ : σ.Occurs Z.coaction) (hυ : υ.Occurs Z.coaction)
      (hζ : C.IsLeviHighestWeight σ ζ) (hη : C.IsLeviHighestWeight υ η) :
      B₀ (parabolicCharacterWeight C χ) ζ = B₀ (parabolicCharacterWeight C χ) η := by
    have he := C.weightForm_sub_rhoU_eq_zero_of_occurring_leviHighestWeights
      Z hZ lam hχ σ υ ζ η hζ hη hσ hυ
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at he
    rw [D.symmetric.eq _ ζ, D.symmetric.eq _ η]
    simp only [χ, C.radicalTranslationCharacter_weight, map_smul, he]
  have he := parabolicCharacter_lowest_iff C χ Z C.compactPositive_le_parabolic hcross τ ξ
  rw [show parabolicCharacterWeight C χ = (2 * (n : ℝ)) • (Q.rhoU.comp C.includeCompact)
    from C.radicalTranslationCharacter_weight n] at he
  -- Lowestness depends only on the compact coaction.  The two Lie
  -- actions are given by different formulas for the same trace twist.
  let c := letI := Z.coaction; RationalComodule.twist (V := Z.V) χ.value
  have hd : (Q.determinantPowerLevi Z n).coaction = c := Q.determinantPowerLevi_coaction Z n
  have hp : (pairCharacterTwist χ Z).coaction = c := pairCharacterTwist_coaction χ Z
  have ht (σ : LeviCompactType B) :
      σ.Occurs (Q.determinantPowerLevi Z n).coaction ↔
        σ.Occurs (pairCharacterTwist χ Z).coaction :=
    Iff.of_eq (congrArg (fun d : TauCeti.Comodule ℂ B Z.V ↦ σ.Occurs d) (hd.trans hp.symm))
  constructor
  · intro h
    exact he.mp ⟨(ht _).mp h.1, h.2.1, fun σ η hσ hη ↦ h.2.2 σ η ((ht σ).mpr hσ) hη⟩
  · intro h
    have h' := he.mpr h
    exact ⟨(ht _).mpr h'.1, h'.2.1, fun σ η hσ hη ↦ h'.2.2 σ η ((ht σ).mp hσ) hη⟩

end ClassicalFPP.BottomLayerCartan

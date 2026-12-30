import AlgebraicFPP.Symplectic.TwistedOccurrence
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourOriginalUnitaryPositivity
import ClassicalFPP.SectionFourParabolicTwistLowest
import ClassicalFPP.SectionFourCharacterTwistForms

/-! Positivity on all dominant lowest types after an actual unitary character twist. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q} {X : HC.{u} ρP.pair}
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
local notation "Z" => I.selectedLevi h23

/-- Ambient positivity fixes one real normalization on every dominant
lowest isotypic space of a unitary character twist that preserves minima. -/
theorem selectedLevi_characterTwist_lowest_positive_scale
    (χ : PairCharacter Q.leviPair)
    (hχ : χ.IsUnitary (Q.leviPairConjugation C.realAdjoint))
    (htwist : ∀ (τ : LeviCompactType B) (ξ : C.Weight),
      C.IsLeviLowest (pairCharacterTwist χ (Z).inducing)
        (characterTwistLeviType χ.value τ) (ξ + parabolicCharacterWeight C χ) ↔
          C.IsLeviLowest (Z).inducing τ ξ)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel ρP D X, v ≠ 0 → 0 < (H.toForm v v).re)
    (b : (pairCharacterTwist χ (Z).inducing).InvariantHermitianForm
      (Q.leviPairConjugation C.realAdjoint)) (hb : b.toForm.Nondegenerate) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ (τ : LeviCompactType B) (η : C.Weight),
      C.IsLeviLowest (pairCharacterTwist χ (Z).inducing) τ η →
      C.compactDominant (η - parabolicCharacterWeight C χ + C.noncompactShift) →
      ∀ v ∈ τ.isotypic (pairCharacterTwist χ (Z).inducing).coaction,
        v ≠ 0 → 0 < (((r : ℂ) • b.toForm) v v).re := by
  let b₀ := pairCharacterUntwistForm χ (Q.leviPairConjugation C.realAdjoint) hχ (Z).inducing b
  obtain ⟨r, hr, hp⟩ := selectedLevi_lowest_isotypics_positive_scale I h23 H hH hpos b₀ hb
  refine ⟨r, hr, ?_⟩
  intro τ η hlow hdom v hv hne
  let σ := characterTwistLeviType χ.value⁻¹ τ
  let ξ := η - parabolicCharacterWeight C χ
  have hcancel : characterTwistLeviType χ.value σ = τ := characterTwistLeviType_cancel χ.value τ
  have hback : C.IsLeviLowest (pairCharacterTwist χ (Z).inducing)
      (characterTwistLeviType χ.value σ) (ξ + parabolicCharacterWeight C χ) := by
    rw [hcancel, show ξ + parabolicCharacterWeight C χ = η from sub_add_cancel _ _]
    exact hlow
  have hlowσ := (htwist σ ξ).mp hback
  have hvσ : v ∈ σ.isotypic (Z).inducing.coaction := by
    have hv' := Eq.mpr (congrArg (fun θ : LeviCompactType B ↦
      v ∈ θ.isotypic (pairCharacterTwist χ (Z).inducing).coaction) hcancel) hv
    exact Eq.mp (congrArg (fun S : Submodule ℂ (Z).inducing.V ↦ v ∈ S)
      (pairTwistLeviType_isotypic χ σ (Z).inducing)) hv'
  exact hp σ ξ hlowσ hdom v hvσ hne

end ClassicalFPP.SectionFour

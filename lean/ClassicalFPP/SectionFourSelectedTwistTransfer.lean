import ClassicalFPP.SectionFourCharacterTwistTypes
import ClassicalFPP.SectionFourCharacterTwistForms
import ClassicalFPP.BottomLayerApplications

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LieAlgebra Module
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} {C : BottomLayerCartan D Q}
  {X : HarishChandraAction P V} (I : BottomLayerInput C X) (h23 : Theorem23Statement P)

local notation "Z" => (I.selectedLevi h23)
local notation "γ" => (Q.leviPairConjugation C.realAdjoint)

/-- A witness in a unitary character twist of the actual selected Levi
constituent transfers to the original irreducible module. Both full isotypic
spaces and the form normalization are constructed by untwisting. -/
theorem first_level_indefinite_of_selected_character_twist
    (χ : PairCharacter Q.leviPair) (hχ : χ.IsUnitary γ)
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (b : (pairCharacterTwist χ (Z).inducing).InvariantHermitianForm γ)
    (hb : b.toForm.Nondegenerate)
    (σ : LeviCompactType B) (τ : CompactType A₀) (Δ : C.Weight)
    (hσ : (characterTwistLeviType χ.value σ).Occurs (pairCharacterTwist χ (Z).inducing).coaction)
    (hσweight : C.IsLeviHighestWeight σ ((Z).lowestWeight + Δ))
    (hdom : C.compactDominant (I.weight + Δ))
    (hτweight : D.IsHighestWeight τ (I.weight + Δ))
    (hneighbor : D.IsNeighbor I.lowestType τ)
    (u : (characterTwistLeviType χ.value (Z).lowestType).isotypic
      (pairCharacterTwist χ (Z).inducing).coaction)
    (v : (characterTwistLeviType χ.value σ).isotypic
      (pairCharacterTwist χ (Z).inducing).coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0) :
    IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
  let b₀ : (Z).LeviForm := pairCharacterUntwistForm χ γ hχ (Z).inducing b
  have hU := characterTwistLeviType_isotypic χ.value (Z).lowestType (Z).inducing.coaction
  have hT := characterTwistLeviType_isotypic χ.value σ (Z).inducing.coaction
  let u₀ : (Z).lowestType.isotypic (Z).inducing.coaction :=
    ⟨u.val, by rw [← hU]; exact u.property⟩
  let v₀ : σ.isotypic (Z).inducing.coaction :=
    ⟨v.val, by rw [← hT]; exact v.property⟩
  have hocc : σ.Occurs (Z).inducing.coaction :=
    (characterTwistLeviType_occurs_iff χ.value σ (Z).inducing.coaction).mp hσ
  exact I.first_level_indefinite h23 H hH b₀ hb σ τ Δ hocc hσweight hdom hτweight
    hneighbor u₀ v₀ hopposite

end ClassicalFPP.SectionFour

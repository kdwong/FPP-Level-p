import AlgebraicFPP.Symplectic.TwistedOccurrence
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFiveQuaternionicSiegelUnitaryTransfer
import ClassicalFPP.SectionFiveQuaternionicHighestWeightUnique
import ClassicalFPP.SectionFiveQuaternionicCompactNorm

/-! Preserved shifted sites and lowest types of the same original selected representation. -/

noncomputable section
open Langlands.HarishChandra
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin (p + 1)) (Fin (q + 1))
local notation "hε" => signaturePlaneSign_square (Fin (p + 1)) (Fin (q + 1))
local notation "P" => originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)
local notation "D" => originalQuaternionicCompactWeightData (p + 1) (q + 1)
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra (p + 1) (q + 1)
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

variable (α : Weight (p + 1)) (β : Weight (q + 1)) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin (p + 1) ⊕ Fin (q + 1))
  (X : HC.{0} (quaternionicSymplecticPresentation (p + 1) (q + 1)).pair)
  (I : ABPTV.BottomLayerInput (quaternionicSiegelBottomLayerCartan α β hα hβ i₀) X)
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)))
local notation "Q" => quaternionicSiegelProperParabolic (p + 1) (q + 1) α β hα hβ i₀
local notation "C" => quaternionicSiegelBottomLayerCartan α β hα hβ i₀
local notation "Z" => I.selectedLevi h23
local notation "χ" => (Q).determinantPairCharacter
local notation "κ" => parabolicCharacterWeight (C) (χ)
local notation "T" => pairCharacterTwist (χ) (Z).inducing

/-- An occurring prescribed type with the original shifted-site multiset
is lowest in the same determinant twist and gives a lowest type of the original representation. -/
theorem quaternionicSiegel_lowest_of_preserved_sites
    (hI : I.weight = (show (C).Weight from originalQuaternionicRowWeight (p + 1) (q + 1) α β))
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation (p + 1) (q + 1)) X) (hH : H.Nondegenerate)
    (f : (Z).LeviForm) (hf : f.toForm.Nondegenerate)
    (a : Weight (p + 1)) (b : Weight (q + 1)) (ha : Antitone a) (hb : Antitone b)
    (hsites : sites a b = sites α β) (θ : LeviCompactType B)
    (ho : θ.Occurs (T).coaction)
    (hh : (C).IsLeviHighestWeight θ
      (quaternionicUnitaryCoordinateWeight (p + 1) (q + 1) (quaternionicUnitaryWeight a b))) :
    (C).IsLeviLowest (T) θ
      (quaternionicUnitaryCoordinateWeight (p + 1) (q + 1) (quaternionicUnitaryWeight a b)) ∧
    ∃ δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)),
      (D).IsHighestWeight δ (originalQuaternionicRowWeight (p + 1) (q + 1) a b) ∧
        (D).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation (p + 1) (q + 1)) X).coaction δ := by
  let η : (C).Weight := originalQuaternionicRowWeight (p + 1) (q + 1) a b
  let ξ := (Z).lowestWeight + (η - I.weight)
  let τ := characterTwistLeviType (χ).value⁻¹ θ
  have hcancel : characterTwistLeviType (χ).value τ = θ := characterTwistLeviType_cancel _ _
  have hw := quaternionicSiegel_twisted_weight_coordinates p q α β hα hβ i₀ X I h23 a b
  have hhighest : (C).IsLeviHighestWeight (characterTwistLeviType (χ).value τ) (ξ + κ) :=
    (congrArg₂ (fun σ w ↦ (C).IsLeviHighestWeight σ w) hcancel hw).mpr hh
  have hhighestτ := (parabolicCharacter_highestWeight_iff (C)
    (quaternionicSiegel_compact_positive α β hα hβ i₀) (χ) τ ξ).mp hhighest
  have hocc : (characterTwistLeviType (χ).value τ).Occurs (T).coaction :=
    (congrArg (fun σ : LeviCompactType B ↦ σ.Occurs (T).coaction) hcancel).mpr ho
  have hoccτ := (pairTwistLeviType_occurs_iff (χ) τ (Z).inducing).mp hocc
  have hdom := originalQuaternionicRowWeight_compactDominant (p + 1) (q + 1) (C) a b ha hb
  have hη : I.weight + (η - I.weight) = η := by abel
  have hdom' : (C).compactDominant (I.weight + (η - I.weight)) :=
    (congrArg (C).compactDominant hη).mpr hdom
  let hsig := I.selectedLevi_signatures h23 H f hH hf
  let comparison := hsig.choose_spec.2
  let hδexists := (comparison τ (η - I.weight) hoccτ hhighestτ hdom').1
  let δ := hδexists.choose
  have hδ : (D).IsHighestWeight δ η :=
    (congrArg ((D).IsHighestWeight δ) hη).mp hδexists.choose_spec.1
  have hδocc := hδexists.choose_spec.2
  have hIhighest : (D).IsHighestWeight I.lowestType
      (originalQuaternionicRowWeight (p + 1) (q + 1) α β) :=
    (congrArg ((D).IsHighestWeight I.lowestType) hI).mp I.highest
  have hcost := originalQuaternionicRowWeight_cost_eq_of_sites (p + 1) (q + 1) a α b β hsites
  have hδlowest : (D).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation (p + 1) (q + 1)) X).coaction δ := by
    refine ⟨hδocc, η, hδ, ?_⟩
    intro σ ν hσ hν
    exact hcost.trans_le (originalQuaternionic_lowest_cost_le p q (ABPTV.inCoordinates (quaternionicSymplecticPresentation (p + 1) (q + 1)) X).coaction I.lowestType
      α β hα hβ I.lowest hIhighest σ ν hσ hν)
  let hinverse := (Z).lowest_inverse δ η hδlowest hδ
  let τref := hinverse.choose
  let ξref := hinverse.choose_spec.choose
  have href := hinverse.choose_spec.choose_spec
  have heξ : ξ = ξref :=
    (congrArg (fun w : (C).Weight ↦ (Z).lowestWeight + (w - I.weight)) href.2).trans
      ((congrArg (fun w : (C).Weight ↦
        (Z).lowestWeight + ((ξref + (C).noncompactShift) - w)) (Z).weight_shift).trans (by abel))
  have hreference : (C).IsLeviLowest (Z).inducing τref ξ :=
    (congrArg ((C).IsLeviLowest (Z).inducing τref) heξ).mpr href.1
  have hlowestτ : (C).IsLeviLowest (Z).inducing τ ξ :=
    ⟨hoccτ, hhighestτ, hreference.2.2⟩
  have htwisted := (quaternionicSiegel_twist_lowest_iff α β hα hβ i₀
    (Z).inducing (Z).irreducible τ ξ).mpr hlowestτ
  exact ⟨(congrArg₂ (fun σ w ↦ (C).IsLeviLowest (T) σ w) hcancel hw).mp htwisted,
    δ, hδ, hδlowest⟩

end ClassicalFPP.SectionFive

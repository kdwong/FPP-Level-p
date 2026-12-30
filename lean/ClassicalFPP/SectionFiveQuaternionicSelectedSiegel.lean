import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFiveQuaternionicSiegelBottomInput
import ClassicalFPP.SectionFiveQuaternionicSiegelHermitianComparison
import ClassicalFPP.SectionFiveQuaternionicSiegelShift
import ClassicalFPP.SectionFiveQuaternionicSiegelTwistLowest

/-! The unitary representation selected from the original quaternionic lowest type. -/

noncomputable section
open Langlands.HarishChandra

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (δ : CompactType (quaternionicCompactProductCoordinateAlgebra p q))
  (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction δ)
  (hδ : (originalQuaternionicCompactWeightData p q).IsHighestWeight δ
    (originalQuaternionicRowWeight p q α β))
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))

local notation "C" => quaternionicSiegelBottomLayerCartan α β hα hβ i₀
local notation "I" => quaternionicSiegelBottomLayerInput α β hα hβ i₀ X δ hX hlow hδ
local notation "Z" => (I).selectedLevi h23
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "χ" => (Q).determinantPairCharacter

/-- The actual irreducible unitary-pair representation selected from the prescribed lowest type. -/
@[instance_reducible] def quaternionicSelectedSiegelModule :
    Representations.{0} (originalQuaternionicSiegelPair p q) :=
  quaternionicSiegelUnitaryModule p q α β hα hβ i₀ (Z).inducing

theorem quaternionicSelectedSiegelModule_irreducible :
    (quaternionicSelectedSiegelModule α β hα hβ i₀ X δ hX hlow hδ h23).IsIrreducible :=
  quaternionicSiegelUnitaryModule_irreducible p q α β hα hβ i₀ (Z).inducing (Z).irreducible

theorem quaternionicSelectedSiegel_lowestWeight :
    (Z).lowestWeight = (show (C).Weight from originalQuaternionicRowWeight p q α β) -
      (C).noncompactShift :=
  eq_sub_iff_add_eq.mpr (Z).weight_shift.symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual inducing lowest weight is `(alpha-q | beta-p)`. -/
theorem quaternionicSelectedSiegel_lowestWeight_coordinates :
    (Z).lowestWeight = originalQuaternionicCoordinateWeight p q
      (Sum.elim (fun i : Fin p ↦ (α i : ℂ) - q) (fun j : Fin q ↦ (β j : ℂ) - p)) := by
  let W := originalQuaternionicCoordinateWeight p q
  have hrow : originalQuaternionicRowWeight p q α β =
      W (Sum.elim (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))) :=
    (originalQuaternionicCoordinateWeight_factors p q _ _).symm
  calc
    (Z).lowestWeight = (show (C).Weight from originalQuaternionicRowWeight p q α β) -
        (C).noncompactShift :=
      quaternionicSelectedSiegel_lowestWeight α β hα hβ i₀ X δ hX hlow hδ h23
    _ = W (Sum.elim (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))) -
        W (Sum.elim (fun _ : Fin p ↦ (q : ℂ)) (fun _ : Fin q ↦ (p : ℂ))) :=
      congrArg₂ Sub.sub hrow (quaternionicSiegel_noncompactShift p q α β hα hβ i₀ (C))
    _ = W (Sum.elim (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) -
        Sum.elim (fun _ : Fin p ↦ (q : ℂ)) (fun _ : Fin q ↦ (p : ℂ))) :=
      (map_sub W _ _).symm
    _ = _ := congrArg W (funext fun i ↦ by cases i <;> rfl)

/-- The actual selected representation after twisting by the full Siegel nilradical determinant. -/
@[instance_reducible] def quaternionicSelectedTwistedSiegelModule :
    Representations.{0} (originalQuaternionicSiegelPair p q) :=
  quaternionicSiegelUnitaryModule p q α β hα hβ i₀ (pairCharacterTwist (χ) (Z).inducing)

theorem quaternionicSelectedTwistedSiegelModule_irreducible :
    (quaternionicSelectedTwistedSiegelModule α β hα hβ i₀ X δ hX hlow hδ h23).IsIrreducible :=
  quaternionicSiegelUnitaryModule_irreducible p q α β hα hβ i₀ _
    (pairCharacterTwist_irreducible (χ) (Z).inducing (Z).irreducible)

/-- The determinant twist and the unitary-pair comparison retain the original form at every pair of vectors. -/
theorem exists_quaternionicSelectedTwistedSiegel_form (b : (Z).LeviForm) :
    ∃ K : (quaternionicSelectedTwistedSiegelModule α β hα hβ i₀ X δ hX hlow hδ h23).InvariantHermitianForm
        (quaternionicSiegelUnitaryConjugation p q α β hα hβ i₀),
      K.toForm = b.toForm :=
  exists_quaternionicSiegelUnitaryForm p q α β hα hβ i₀ _
    (pairCharacterTwistForm (χ) ((Q).leviPairConjugation (C).realAdjoint)
      ((Q).determinantPairCharacter_unitary (C).realAdjoint) (Z).inducing b)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The twisted inducing lowest type has precisely the prescribed quaternionic-to-unitary weight. -/
theorem quaternionicSelectedSiegel_twisted_lowest :
    (C).IsLeviLowest (pairCharacterTwist (χ) (Z).inducing)
      (characterTwistLeviType (χ).value (Z).lowestType)
      (originalQuaternionicCoordinateWeight p q
        (Sum.elim (fun i : Fin p ↦ (α i : ℂ) + (p + 1 : ℕ))
          (fun j : Fin q ↦ (β j : ℂ) + (q + 1 : ℕ)))) := by
  let W := originalQuaternionicCoordinateWeight p q
  have hw : (Z).lowestWeight + parabolicCharacterWeight (C) (χ) =
      W (Sum.elim (fun i : Fin p ↦ (α i : ℂ) + (p + 1 : ℕ))
        (fun j : Fin q ↦ (β j : ℂ) + (q + 1 : ℕ))) := by
    calc
      _ = W (Sum.elim (fun i : Fin p ↦ (α i : ℂ) - q)
          (fun j : Fin q ↦ (β j : ℂ) - p)) +
          W (fun _ ↦ ((p + q + 1 : ℕ) : ℂ)) :=
        congrArg₂ Add.add
          (quaternionicSelectedSiegel_lowestWeight_coordinates α β hα hβ i₀ X δ hX hlow hδ h23)
          (quaternionicSiegel_determinantWeight p q α β hα hβ i₀ (C))
      _ = W (Sum.elim (fun i : Fin p ↦ (α i : ℂ) - q)
          (fun j : Fin q ↦ (β j : ℂ) - p) + (fun _ ↦ ((p + q + 1 : ℕ) : ℂ))) :=
        (map_add W _ _).symm
      _ = _ := congrArg W (funext fun i ↦ by
        cases i <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr,
          Nat.cast_add, Nat.cast_one] <;> ring)
  exact hw ▸ (quaternionicSiegel_twist_lowest_iff α β hα hβ i₀
    (Z).inducing (Z).irreducible (Z).lowestType (Z).lowestWeight).mpr (Z).lowest

end ClassicalFPP.SectionFive

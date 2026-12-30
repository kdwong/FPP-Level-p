import AlgebraicFPP.Symplectic.TwistedOccurrence
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFiveQuaternionicSiegelTwistLowest
import ClassicalFPP.SectionFiveQuaternionicSignedSignatureTransfer

/-! Opposite signs in the determinant twist of the actual selected Siegel module. -/

noncomputable section
open Langlands.HarishChandra
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 300000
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

/-- Untwisting the two actual isotypic spaces transfers opposite signs
from any lowest type of the determinant twist to the first noncompact level. -/
theorem quaternionicSiegel_twisted_signed_shifted_indefinite
    (a : Weight (p + 1)) (b : Weight (q + 1)) (ha : Antitone a) (hb : Antitone b)
    (s : Fin (p + 1) ⊕ Fin (p + 1)) (t : Fin (q + 1) ⊕ Fin (q + 1))
    (hs : Antitone (minusculeShift a s) ∧ ∀ k, 0 ≤ minusculeShift a s k)
    (ht : Antitone (minusculeShift b t) ∧ ∀ k, 0 ≤ minusculeShift b t k)
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation (p + 1) (q + 1)) X) (hH : H.Nondegenerate)
    (f : (Z).LeviForm) (hf : f.toForm.Nondegenerate)
    (σ₀ σ₁ : LeviCompactType B)
    (h₀ : (C).IsLeviLowest (T) σ₀
      ((Z).lowestWeight +
        ((show (C).Weight from originalQuaternionicRowWeight (p + 1) (q + 1) a b) - I.weight) + κ))
    (h₁ : σ₁.Occurs (T).coaction)
    (h₁weight : (C).IsLeviHighestWeight σ₁
      ((Z).lowestWeight +
        ((show (C).Weight from originalQuaternionicRowWeight (p + 1) (q + 1) a b) +
          (show (C).Weight from originalQuaternionicSignedShift (p + 1) (q + 1) s t) - I.weight) + κ))
    (hdom₀ : (C).compactDominant (originalQuaternionicRowWeight (p + 1) (q + 1) a b))
    (hdom₁ : (C).compactDominant
      ((show (C).Weight from originalQuaternionicRowWeight (p + 1) (q + 1) a b) +
        (show (C).Weight from originalQuaternionicSignedShift (p + 1) (q + 1) s t)))
    (u : σ₀.isotypic (T).coaction) (v : σ₁.isotypic (T).coaction)
    (hopposite : (f.toForm u.val u.val).re * (f.toForm v.val v.val).re < 0) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation (p + 1) (q + 1)) D X) := by
  let η₀ : (C).Weight := originalQuaternionicRowWeight (p + 1) (q + 1) a b
  let Δ : (C).Weight := originalQuaternionicSignedShift (p + 1) (q + 1) s t
  let ξ₀ := (Z).lowestWeight + (η₀ - I.weight)
  let ξ₁ := (Z).lowestWeight + (η₀ + Δ - I.weight)
  let τ₀ := characterTwistLeviType (χ).value⁻¹ σ₀
  let τ₁ := characterTwistLeviType (χ).value⁻¹ σ₁
  have hc₀ : characterTwistLeviType (χ).value τ₀ = σ₀ := characterTwistLeviType_cancel _ _
  have hc₁ : characterTwistLeviType (χ).value τ₁ = σ₁ := characterTwistLeviType_cancel _ _
  have hlow : (C).IsLeviLowest (T) (characterTwistLeviType (χ).value τ₀) (ξ₀ + κ) :=
    Eq.mpr (congrArg (fun σ : LeviCompactType B ↦ (C).IsLeviLowest (T) σ (ξ₀ + κ)) hc₀) h₀
  have hlow₀ := (quaternionicSiegel_twist_lowest_iff α β hα hβ i₀
    (Z).inducing (Z).irreducible τ₀ ξ₀).mp hlow
  have hhighest : (C).IsLeviHighestWeight (characterTwistLeviType (χ).value τ₁) (ξ₁ + κ) :=
    Eq.mpr (congrArg (fun σ : LeviCompactType B ↦ (C).IsLeviHighestWeight σ (ξ₁ + κ)) hc₁) h₁weight
  have hhighest₁ := (parabolicCharacter_highestWeight_iff (C)
    (quaternionicSiegel_compact_positive α β hα hβ i₀) (χ) τ₁ ξ₁).mp hhighest
  have hocc : (characterTwistLeviType (χ).value τ₁).Occurs (T).coaction :=
    Eq.mpr (congrArg (fun σ : LeviCompactType B ↦ σ.Occurs (T).coaction) hc₁) h₁
  have hocc₁ := (pairTwistLeviType_occurs_iff (χ) τ₁ (Z).inducing).mp hocc
  have hU : σ₀.isotypic (T).coaction = τ₀.isotypic (Z).inducing.coaction :=
    (congrArg (fun σ : LeviCompactType B ↦ σ.isotypic (T).coaction) hc₀).symm.trans
      (pairTwistLeviType_isotypic (χ) τ₀ (Z).inducing)
  have hV : σ₁.isotypic (T).coaction = τ₁.isotypic (Z).inducing.coaction :=
    (congrArg (fun σ : LeviCompactType B ↦ σ.isotypic (T).coaction) hc₁).symm.trans
      (pairTwistLeviType_isotypic (χ) τ₁ (Z).inducing)
  let u₀ : τ₀.isotypic (Z).inducing.coaction :=
    ⟨u.val, Eq.mp (congrArg (fun S : Submodule ℂ (Z).inducing.V ↦ u.val ∈ S) hU) u.property⟩
  let v₀ : τ₁.isotypic (Z).inducing.coaction :=
    ⟨v.val, Eq.mp (congrArg (fun S : Submodule ℂ (Z).inducing.V ↦ v.val ∈ S) hV) v.property⟩
  exact originalQuaternionic_signed_shifted_first_level_indefinite p q a b ha hb (C) I h23
    s t hs ht H hH f hf τ₀ τ₁ hlow₀ hocc₁ hhighest₁ hdom₀ hdom₁ u₀ v₀ hopposite

end ClassicalFPP.SectionFive

import AlgebraicFPP.Symplectic.TwistedOccurrence
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourOriginalParabolicTransfer
import ClassicalFPP.SectionFourOriginalPieriTheorem
import ClassicalFPP.SectionFourOriginalCompactTypes
import ClassicalFPP.SectionFourContentTransformFactors

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification
variable {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "Q" => contentTransformParabolic (n + 1) μ hμ F hmono hodd hs
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1)
  (F ∘ signedContent μ)
set_option backward.isDefEq.respectTransparency.types false
variable (C : BottomLayerCartan (originalNativeCompactWeightData (n + 1))
    (contentTransformParabolic (n + 1) μ hμ F hmono hodd hs))
  {X : HC.{0} (splitSymplecticPresentation (n + 1)).pair}
  (I : ABPTV.BottomLayerInput C X)
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))
local notation "Z" => I.selectedLevi h23
local notation "χ" => originalGradedCommonDeterminantCharacter (n + 1) (F ∘ signedContent μ)
local notation "κ" => parabolicCharacterWeight C (χ)
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "ζ" => contentTransformTwistedWeight (n + 1) μ hμ F hmono hodd hs C
local notation "ω" => originalNativeCompactWeight (n + 1)

set_option backward.isDefEq.respectTransparency.types true

/-- The compact signature comparison for the actual transformed common determinant
twist. The base row may be the original row or an independently obtained
reversed lowest row of the same ambient representation. -/
theorem contentTransform_lemma42_compact_transfer
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (b : (T).InvariantHermitianForm ((Q).leviPairConjugation C.realAdjoint))
    (hb : b.toForm.Nondegenerate)
    (ν : Fin (n + 1) → ℤ) (hν : Antitone ν)
    (ε : UnitaryDirection) (i j : Fin (n + 1))
    (hp : 0 < signedContent ν i) (hn : signedContent ν j < 0)
    (hrows : IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε i j))
    (τ₀ τ₁ : LeviCompactType B)
    (hlow : C.IsLeviLowest (T) τ₀ (ζ ν))
    (hweight : C.IsLeviHighestWeight τ₁ (ζ (unfoldedDirectionalWeight ν ε i j)))
    (u : τ₀.isotypic (T).coaction) (v : τ₁.isotypic (T).coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0) :
    Antitone (unfoldedDirectionalWeight ν ε i j) ∧
      IsDirectionalHorizontalTwoStrip ε ν (unfoldedDirectionalWeight ν ε i j) ∧
      IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (D) X) := by
  let w : (Fin (n + 1) → ℤ) → C.Weight :=
    fun ρ ↦ originalNativeCompactWeight (n + 1) (fun k ↦ (ρ k : ℂ))
  have hsurj : Function.Surjective (characterTwistLeviType (χ).value) :=
    fun τ ↦ ⟨characterTwistLeviType (χ).value⁻¹ τ, characterTwistLeviType_cancel (χ).value τ⟩
  obtain ⟨σ₀, rfl⟩ := hsurj τ₀
  obtain ⟨σ₁, rfl⟩ := hsurj τ₁
  have he (ρ : Fin (n + 1) → ℤ) :
      ζ ρ = ((Z).lowestWeight + (w ρ - I.weight)) + κ := by
    have hz : (Z).lowestWeight = I.weight - C.noncompactShift :=
      eq_sub_iff_add_eq.mpr (Z).weight_shift.symm
    calc
      ζ ρ = (w ρ - C.noncompactShift) + κ := rfl
      _ = ((I.weight - C.noncompactShift) + (w ρ - I.weight)) + κ := by abel
      _ = ((Z).lowestWeight + (w ρ - I.weight)) + κ :=
        congrArg (fun η : C.Weight ↦ (η + (w ρ - I.weight)) + κ) hz.symm
  have hlow' := Eq.mp (congrArg (fun η : C.Weight ↦ C.IsLeviLowest (T)
    (characterTwistLeviType (χ).value σ₀) η) (he ν)) hlow
  have hweight' := Eq.mp (congrArg (fun η : C.Weight ↦ C.IsLeviHighestWeight
    (characterTwistLeviType (χ).value σ₁) η) (he _)) hweight
  have h₀ := (contentTransformCommonTwist_lowest_iff (n + 1) μ hμ F hmono hodd hs C (Z).inducing
    (Z).irreducible σ₀ _).mp hlow'
  have h₁ := (parabolicCharacter_highestWeight_iff C
    (contentTransformParabolic_compact_positive (n + 1) μ hμ F hmono hodd hs) (χ) σ₁ _).mp hweight'
  let b₀ : (Z).LeviForm := pairCharacterUntwistForm (χ) _
    (contentTransformCommonDeterminant_unitary (n + 1) μ hμ F hmono hodd hs C.realAdjoint) (Z).inducing b
  have hU := pairTwistLeviType_isotypic (χ) σ₀ (Z).inducing
  have hV := pairTwistLeviType_isotypic (χ) σ₁ (Z).inducing
  let u₀ : σ₀.isotypic (Z).inducing.coaction :=
    ⟨u.val, Eq.mp (congrArg (fun S : Submodule ℂ (Z).inducing.V ↦ u.val ∈ S) hU) u.property⟩
  let v₀ : σ₁.isotypic (Z).inducing.coaction :=
    ⟨v.val, Eq.mp (congrArg (fun S : Submodule ℂ (Z).inducing.V ↦ v.val ∈ S) hV) v.property⟩
  exact (parabolic_compact_transfer I h23 w
    (originalCompactDominant_of_antitone_anyParabolic (n + 1) C)
    (fun ρ hρ ε i j hij hp hn hrows δ₀ δ₁ hw₀ hw₁ ↦
      original_directional_neighbor_unconditional δ₀ δ₁ ρ hρ ε i j hij hp hn hrows hw₀ hw₁)
    H hH b₀ hb ν hν ε i j hp hn hrows σ₀ σ₁ h₀ h₁ u₀ v₀ hopposite).2

end ClassicalFPP.SectionFour

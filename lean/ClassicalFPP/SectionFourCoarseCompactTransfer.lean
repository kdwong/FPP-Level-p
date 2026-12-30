import AlgebraicFPP.Symplectic.TwistedOccurrence
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourOriginalParabolicTransfer
import ClassicalFPP.SectionFourOriginalPieriTheorem
import ClassicalFPP.SectionFourOriginalCompactTypes
import ClassicalFPP.SectionFourCoarseSelectedWeights
import ClassicalFPP.SectionFourCoarseTwistLowest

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

private def untwistIsotypicVector {B g : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
    (χ : PairCharacter P) (τ : LeviCompactType B) (Z : Representations.{0} P)
    (v : (characterTwistLeviType χ.value τ).isotypic (pairCharacterTwist χ Z).coaction) :
    τ.isotypic Z.coaction :=
  ⟨v.val,(SetLike.ext_iff.mp (pairTwistLeviType_isotypic χ τ Z) v.val).mp v.property⟩

private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification
variable {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "Q" => coarseContentParabolic (n + 1) μ hμ hc
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1)
  (signContentGrading (signedContent μ))
set_option backward.isDefEq.respectTransparency.types false
variable (C : BottomLayerCartan (originalNativeCompactWeightData (n + 1))
    (coarseContentParabolic (n + 1) μ hμ hc))
  {X : HC.{0} (splitSymplecticPresentation (n + 1)).pair}
  (I : ABPTV.BottomLayerInput C X)
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))
local notation "Z" => I.selectedLevi h23
local notation "χ" => coarseDeterminantCharacter (n + 1) (signedContent μ)
local notation "κ" => parabolicCharacterWeight C (χ)
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "ζ" => coarseContentTwistedWeight (n + 1) μ hμ hc C
local notation "ω" => originalNativeCompactWeight (n + 1)

/-- The compact signature comparison for the actual merged determinant
twist. The base row may be the original row or an independently obtained
reversed lowest row of the same ambient representation. -/
theorem coarse_lemma42_compact_transfer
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
      ζ ρ = ((Z).lowestWeight + (w ρ - I.weight)) + κ :=
    coarseContentTwistedWeight_shift (n + 1) μ hμ hc C (Z) ρ
  rw [he] at hlow hweight
  have h₀ := (coarseContentTwist_lowest_iff (n + 1) μ hμ hc C (Z).inducing
    (Z).irreducible σ₀ _).mp hlow
  have h₁ := (parabolicCharacter_highestWeight_iff C
    (coarseContentParabolic_compact_positive (n + 1) μ hμ hc) (χ) σ₁ _).mp hweight
  let b₀ : (Z).LeviForm := pairCharacterUntwistForm (χ) _
    (coarseDeterminant_unitary (n + 1) μ hμ hc C.realAdjoint) (Z).inducing b
  let u₀ := untwistIsotypicVector (χ) σ₀ (Z).inducing u
  let v₀ := untwistIsotypicVector (χ) σ₁ (Z).inducing v
  exact (parabolic_compact_transfer I h23 w
    (originalCompactDominant_of_antitone_anyParabolic (n + 1) C)
    (fun ρ hρ ε i j hij hp hn hrows δ₀ δ₁ hw₀ hw₁ ↦
      original_directional_neighbor_unconditional δ₀ δ₁ ρ hρ ε i j hij hp hn hrows hw₀ hw₁)
    H hH b₀ hb ν hν ε i j hp hn hrows σ₀ σ₁ h₀ h₁ u₀ v₀ hopposite).2

end ClassicalFPP.SectionFour

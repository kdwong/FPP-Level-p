import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourOriginalUnitaryWitnessTypes
import ClassicalFPP.SectionFourOriginalLemma42Transfer

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
private local instance unitaryTransferRealKilling (m : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance unitaryTransferComplexKilling (m : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
variable (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
  (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
  (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).IsIrreducible)
  (hlowδ : (originalNativeCompactWeightData (n + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ)
  (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
    (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))

local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "C" => originalContentBottomLayerCartan (n + 1) μ hμ hc
local notation "Q" => originalContentParabolic (n + 1) μ hμ hc
local notation "I" => originalContentBottomLayerInput (n + 1) μ hμ hc X δ hX hlowδ hδ
local notation "Z" => (I).selectedLevi h23
local notation "χ" => originalCommonDeterminantCharacter (n + 1) μ
local notation "κ" => originalCommonDeterminantWeight (n + 1) μ hμ hc (C)
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "c" => signedContent μ
local notation "ζ" => originalContentTwistedWeight (n + 1) μ hμ hc (C)

variable (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "c₁" => c ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => c ∘ (Axes).symm ∘ Sum.inr
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)
local notation "P₁" => originalGradedLeviPair (p + q) (c₁)
local notation "P₂" => originalGradedLeviPair r (c₂)
local notation "Bfull" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) c
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Φ" => contentLocalProductComplexHopfEquiv c a ha
local notation "η" => (fun i : Fin r ↦ originalNativeCompactWeightCoordinates (n + 1)
  (ζ μ) ((Axes).symm (.inr i)))

set_option maxHeartbeats 800000 in
/-- A directional witness on the actual unitary factor gives first-level
indefiniteness in the original representation. The original prescribed
Levi minimum supplies lowestness of the constructed base compact type. -/
theorem original_lemma42_actual_unitary_transfer
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (b : (T).InvariantHermitianForm ((Q).leviPairConjugation (C).realAdjoint))
    (hb : b.toForm.Nondegenerate)
    (F : UnitarySignatureContext (P₁) p q)
    (hcompact : ∀ η₀ hη₀, (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight
      (F.compactType η₀ hη₀) η₀)
    (Y : Representations.{0} (P₁)) (W : Representations.{0} (P₂))
    (HY : Y.InvariantHermitianForm F.conjugation)
    (HW : W.InvariantHermitianForm (originalGradedLeviPairConjugation r (c₂)))
    (hW : W.IsIrreducible) (hHW : HW.toForm ≠ 0)
    (E : letI := productRationalTensor Y.coaction W.coaction
      letI := corestrictRationalComodule («C» := Bfull) («D» := Bprod)
        (Φ).toBialgHom.toCoalgHom (T).coaction
      Hom ℂ (Bprod) (Y.V ⊗[ℂ] W.V) (T).V)
    (hform : ∀ y w, b.toForm (E (y ⊗ₜ[ℂ] w)) (E (y ⊗ₜ[ℂ] w)) =
      HY.toForm y y * HW.toForm w w)
    (σ : CompactType A₂) (hσ : σ.Occurs W.coaction)
    (w : Fin σ.dim → ℂ) (hw : OriginalNativeMatrixHighestVector (c₂) σ.action (η) w)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hpos : F.PositiveOnModule Y HY (contentLocalTwistedWeight c a μ))
    (hwit : F.DirectionalWitnessOnModule Y HY (contentLocalTwistedWeight c a μ) ε i j)
    (hrows : IsFoldedRowDominant μ (unfoldedDirectionalWeight μ ε
      (contentLevelIndex c a i) (contentNegativeLevelIndex c a j))) :
    let ν := unfoldedDirectionalWeight μ ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)
    Antitone ν ∧
    (match ε with
      | .plus => IsHorizontalTwoStrip μ ν
      | .minus => IsHorizontalTwoStrip ν μ) ∧
    (∀ k : Fin n, signedContent μ k.castSucc - signedContent μ k.succ ≤
      (μ k.castSucc : ℝ) - μ k.succ + 1) ∧
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (D) X) := by
  intro ν
  obtain ⟨hη₀, hshift, θ₀, θ₁, _, _, ho₀, _, hh₀, hh₁, u, v, hu, hv, hs, _⟩ :=
    originalUnitary_directional_witness_types (n + 1) μ hμ hc (C) a ha F hcompact Y W HY HW hW hHW
      (T).coaction E b.toForm hform σ hσ w hw μ (fun _ _ ↦ rfl) ε i j hpos hwit
  let τ₀ := originalContentLocalProductLeviType c a ha θ₀
  let τ₁ := originalContentLocalProductLeviType c a ha θ₁
  have he := originalContentTwistedWeight_selected (n + 1) μ hμ hc (C) (Z) rfl μ
  simp only [sub_self, add_zero] at he
  have hbase := (original_commonTwist_lowest_iff (n + 1) μ hμ hc (C)
    (Z).inducing (Z).irreducible (Z).lowestType (Z).lowestWeight).mpr (Z).lowest
  have hh₀' : (C).IsLeviHighestWeight τ₀ ((Z).lowestWeight + κ) :=
    Eq.mp (congrArg (fun ξ : (C).Weight ↦ (C).IsLeviHighestWeight τ₀ ξ) he) hh₀
  have hl : (C).IsLeviLowest (T) τ₀ ((Z).lowestWeight + κ) :=
    ⟨ho₀, hh₀', hbase.2.2⟩
  let wμ : (C).Weight := originalNativeCompactWeight (n + 1) (fun t ↦ (μ t : ℂ))
  have he₀ : (Z).lowestWeight + κ =
      ((Z).lowestWeight + (wμ - (I).weight)) + κ := by
    change (Z).lowestWeight + κ = ((Z).lowestWeight + (wμ - wμ)) + κ
    simp only [sub_self, add_zero]
  have hl' := Eq.mp (congrArg (fun ξ : (C).Weight ↦ (C).IsLeviLowest (T) τ₀ ξ) he₀) hl
  have hh₁' := Eq.mp (congrArg (fun ξ : (C).Weight ↦ (C).IsLeviHighestWeight τ₁ ξ)
    (originalContentTwistedWeight_selected (n + 1) μ hμ hc (C) (Z) rfl
      (unfoldedDirectionalWeight μ ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)))) hh₁
  have hp : 0 < c (contentLevelIndex c a i) := by
    rw [contentLevelIndex_level c a i]
    exact ha
  have hn : c (contentNegativeLevelIndex c a j) < 0 := by
    rw [contentNegativeLevelIndex_level c a j]
    exact neg_neg_of_pos ha
  have ht := original_lemma42_compact_transfer μ hμ hc X δ hX hlowδ hδ h23 H hH b hb
    μ ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j) hp hn hrows τ₀ τ₁
    hl' hh₁' ⟨u, hu⟩ ⟨v, hv⟩ hs
  cases ε <;> exact ht.2

end ClassicalFPP.SectionFour

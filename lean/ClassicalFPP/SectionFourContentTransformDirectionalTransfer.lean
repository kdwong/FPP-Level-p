import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourContentTransformCompactTransfer
import ClassicalFPP.SectionFourContentTransformWitnessTypes

/-! Directional transfer from one actual transformed content factor. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem invariantForm_cast_toForm {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation] {Y : Representations P}
    {γ γ' : PairConjugation P} (h : γ = γ') (H : Y.InvariantHermitianForm γ') :
    (h.symm ▸ H : Y.InvariantHermitianForm γ).toForm = H.toForm := by cases h; rfl

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData (n + 1))
    (contentTransformParabolic (n + 1) μ hμ F hmono hodd hs))
  (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))
  (a : ℝ) (ha : 0 < a)
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic (n + 1) μ hμ F hmono hodd hs
local notation "Z" => I.selectedLevi h23
local notation "χ" => originalGradedCommonDeterminantCharacter (n + 1) c
local notation "κ" => parabolicCharacterWeight C (χ)
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "ζ" => contentTransformTwistedWeight (n + 1) μ hμ F hmono hodd hs C
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "c₁" => c ∘ (Axes).symm ∘ Sum.inl
local notation "P₁" => originalGradedLeviPair (p + q) (c₁)
local notation "Γ₁" => originalGradedLeviPairConjugation (p + q) (c₁)
local notation "Factors" => ContentTransformSelectedLeviFactors (n + 1) μ hμ F hmono hodd hs C X I h23 a ha

/-- The actual factor form under the stated identical unitary real form. -/
def contentTransformUnitaryForm (S : Factors) (U : UnitarySignatureContext (P₁) p q)
    (hγ : U.conjugation = Γ₁) : S.Y.InvariantHermitianForm U.conjugation :=
  hγ.symm ▸ S.HY

private theorem contentTransformUnitaryForm_toForm
    (S : Factors) (U : UnitarySignatureContext (P₁) p q) (hγ : U.conjugation = Γ₁) :
    (contentTransformUnitaryForm μ hμ F hmono hodd hs C X I h23 a ha S U hγ).toForm =
      S.HY.toForm := invariantForm_cast_toForm hγ S.HY

/-- A directional witness on the chosen actual factor gives a dominant
horizontal two-strip and an indefinite form on the first noncompact
level of the same original representation. The full-Levi occurrence,
highest weights, spectator and base minimum are all derived. -/
theorem contentTransform_lemma42_directional_transfer
    (hI : I.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate) (S : Factors)
    (U : UnitarySignatureContext (P₁) p q) (hγ : U.conjugation = Γ₁)
    (hcompact : ∀ ν hν, (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight
      (U.compactType ν hν) ν)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hpos : U.PositiveOnModule S.Y
      (contentTransformUnitaryForm μ hμ F hmono hodd hs C X I h23 a ha S U hγ)
        (contentLocalTwistedWeight c a μ))
    (hwit : U.DirectionalWitnessOnModule S.Y
      (contentTransformUnitaryForm μ hμ F hmono hodd hs C X I h23 a ha S U hγ)
        (contentLocalTwistedWeight c a μ) ε i j)
    (hrows : IsFoldedRowDominant μ (unfoldedDirectionalWeight μ ε
      (contentLevelIndex c a i) (contentNegativeLevelIndex c a j))) :
    let ν := unfoldedDirectionalWeight μ ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)
    Antitone ν ∧ IsDirectionalHorizontalTwoStrip ε μ ν ∧
      (∀ k : Fin n, signedContent μ k.castSucc - signedContent μ k.succ ≤
        (μ k.castSucc : ℝ) - μ k.succ + 1) ∧
      IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X) := by
  intro ν
  obtain ⟨σ, hσ, w, hw⟩ := contentTransformSelectedLevi_prescribed_spectator
    (n + 1) μ hμ F hmono hodd hs C X I h23 a ha hI S
  let HY := contentTransformUnitaryForm μ hμ F hmono hodd hs C X I h23 a ha S U hγ
  have hHY : HY.toForm = S.HY.toForm :=
    contentTransformUnitaryForm_toForm μ hμ F hmono hodd hs C X I h23 a ha S U hγ
  have hform : ∀ y w, S.b.toForm (S.E (y ⊗ₜ[ℂ] w)) (S.E (y ⊗ₜ[ℂ] w)) =
      HY.toForm y y * S.HW.toForm w w := by
    intro y w
    exact (S.E_form y y w w).trans
      (congrArg (fun B : S.Y.V →ₗ⋆[ℂ] S.Y.V →ₗ[ℂ] ℂ ↦ B y y * S.HW.toForm w w) hHY).symm
  obtain ⟨_, _, θ₀, θ₁, _, _, ho₀, _, hh₀, hh₁, u, v, hu, hv, hop, _⟩ :=
    contentTransformUnitary_directional_witness_types (n + 1) μ hμ F hmono hodd hs C a ha
      U hcompact S.Y S.W HY S.HW S.W_irreducible S.HW_ne_zero (T).coaction S.E
      S.b.toForm hform σ hσ w hw μ (fun _ _ ↦ rfl) ε i j hpos hwit
  let τ₀ := originalContentLocalProductLeviType c a ha θ₀
  let τ₁ := originalContentLocalProductLeviType c a ha θ₁
  have hbase := (contentTransformCommonTwist_lowest_iff (n + 1) μ hμ F hmono hodd hs C
    (Z).inducing (Z).irreducible (Z).lowestType (Z).lowestWeight).mpr (Z).lowest
  let wμ : C.Weight := originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))
  have hz : (Z).lowestWeight = wμ - C.noncompactShift :=
    eq_sub_iff_add_eq.mpr (hI.symm.trans (Z).weight_shift).symm
  have he : ζ μ = (Z).lowestWeight + κ := by
    change wμ - C.noncompactShift + κ = _
    rw [hz]
  have hbase' : C.IsLeviLowest (T)
      (characterTwistLeviType (χ).value (Z).lowestType) (ζ μ) :=
    Eq.mpr (congrArg (fun ξ : C.Weight ↦ C.IsLeviLowest (T)
      (characterTwistLeviType (χ).value (Z).lowestType) ξ) he) hbase
  have hmin : C.IsLeviLowest (T) τ₀ (ζ μ) := ⟨ho₀, hh₀, hbase'.2.2⟩
  have hzero : F 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  have hp : 0 < signedContent μ (contentLevelIndex c a i) := by
    by_contra! h
    have he := hmono h
    have hlevel : F (signedContent μ (contentLevelIndex c a i)) = a :=
      contentLevelIndex_level c a i
    rw [hzero, hlevel] at he
    linarith
  have hn : signedContent μ (contentNegativeLevelIndex c a j) < 0 := by
    by_contra! h
    have he := hmono h
    have hlevel : F (signedContent μ (contentNegativeLevelIndex c a j)) = -a :=
      contentNegativeLevelIndex_level c a j
    rw [hzero, hlevel] at he
    linarith
  obtain ⟨hν, hstrip, hindef⟩ := contentTransform_lemma42_compact_transfer μ hμ F hmono hodd hs
    C I h23 H hH S.b S.b_nondegenerate μ hμ ε (contentLevelIndex c a i)
    (contentNegativeLevelIndex c a j) hp hn hrows τ₀ τ₁ hmin hh₁ ⟨u, hu⟩ ⟨v, hv⟩ hop
  exact ⟨hν, hstrip, adjacent_content_bound μ hμ, hindef⟩

end ClassicalFPP.SectionFour

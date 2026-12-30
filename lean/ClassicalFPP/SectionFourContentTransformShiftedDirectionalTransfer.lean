import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourContentTransformDirectionalTransfer
import ClassicalFPP.SectionFourContentTransformReversedLowest
import ClassicalFPP.SectionFourContentTransformReversalContents
import ClassicalFPP.SectionFourActualUnitaryPredicateTransport

/-! Directional transfer from one actual transformed content factor. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups CategoryTheory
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

private theorem shiftedUnitaryForm_toForm
    (S : Factors) (U : UnitarySignatureContext (P₁) p q) (hγ : U.conjugation = Γ₁) :
    (contentTransformUnitaryForm μ hμ F hmono hodd hs C X I h23 a ha S U hγ).toForm =
      S.HY.toForm := invariantForm_cast_toForm hγ S.HY

/-- Transfer from an independently established lowest row of the same
selected module, while retaining the original prescribed spectator. -/
theorem contentTransform_lemma42_shifted_directional_transfer
    (hI : I.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate) (S : Factors)
    (U : UnitarySignatureContext (P₁) p q) (hγ : U.conjugation = Γ₁)
    (hcompact : ∀ κ hκ, (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight
      (U.compactType κ hκ) κ)
    (ν : Fin (n + 1) → ℤ) (hν : Antitone ν)
    (hgrading : F ∘ signedContent ν = c) (hout : ∀ i, |c i| ≠ a → ν i = μ i)
    (τ : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) c))
    (hmin : C.IsLeviLowest (T) τ (ζ ν))
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hpos : U.PositiveOnModule S.Y
      (contentTransformUnitaryForm μ hμ F hmono hodd hs C X I h23 a ha S U hγ)
        (contentLocalTwistedWeight c a ν))
    (hwit : U.DirectionalWitnessOnModule S.Y
      (contentTransformUnitaryForm μ hμ F hmono hodd hs C X I h23 a ha S U hγ)
        (contentLocalTwistedWeight c a ν) ε i j)
    (hrows : IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε
      (contentLevelIndex c a i) (contentNegativeLevelIndex c a j))) :
    OriginalLemma42Conclusion X H ν ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j) := by
  obtain ⟨σ, hσ, w, hw⟩ := contentTransformSelectedLevi_prescribed_spectator
    (n + 1) μ hμ F hmono hodd hs C X I h23 a ha hI S
  let HY := contentTransformUnitaryForm μ hμ F hmono hodd hs C X I h23 a ha S U hγ
  have hHY : HY.toForm = S.HY.toForm :=
    shiftedUnitaryForm_toForm μ hμ F hmono hodd hs C X I h23 a ha S U hγ
  have hform : ∀ y w, S.b.toForm (S.E (y ⊗ₜ[ℂ] w)) (S.E (y ⊗ₜ[ℂ] w)) =
      HY.toForm y y * S.HW.toForm w w := by
    intro y w
    exact (S.E_form y y w w).trans
      (congrArg (fun B : S.Y.V →ₗ⋆[ℂ] S.Y.V →ₗ[ℂ] ℂ ↦ B y y * S.HW.toForm w w) hHY).symm
  obtain ⟨_, _, θ₀, θ₁, _, _, ho₀, _, hh₀, hh₁, u, v, hu, hv, hop, _⟩ :=
    contentTransformUnitary_directional_witness_types (n + 1) μ hμ F hmono hodd hs C a ha
      U hcompact S.Y S.W HY S.HW S.W_irreducible S.HW_ne_zero (T).coaction S.E
      S.b.toForm hform σ hσ w hw ν hout ε i j hpos hwit
  let τ₀ := originalContentLocalProductLeviType c a ha θ₀
  let τ₁ := originalContentLocalProductLeviType c a ha θ₁
  have hmin₀ : C.IsLeviLowest (T) τ₀ (ζ ν) := ⟨ho₀, hh₀, hmin.2.2⟩
  have hzero : F 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  have hp : 0 < signedContent ν (contentLevelIndex c a i) := by
    by_contra! h
    have he := hmono h
    have hlevel : F (signedContent ν (contentLevelIndex c a i)) = a :=
      (congrFun hgrading _).trans (contentLevelIndex_level c a i)
    rw [hzero, hlevel] at he
    linarith
  have hn : signedContent ν (contentNegativeLevelIndex c a j) < 0 := by
    by_contra! h
    have he := hmono h
    have hlevel : F (signedContent ν (contentNegativeLevelIndex c a j)) = -a :=
      (congrFun hgrading _).trans (contentNegativeLevelIndex_level c a j)
    rw [hzero, hlevel] at he
    linarith
  obtain ⟨hnext, hstrip, hindef⟩ := contentTransform_lemma42_compact_transfer μ hμ F hmono hodd hs
    C I h23 H hH S.b S.b_nondegenerate ν hν ε (contentLevelIndex c a i)
    (contentNegativeLevelIndex c a j) hp hn hrows τ₀ τ₁ hmin₀ hh₁ ⟨u, hu⟩ ⟨v, hv⟩ hop
  cases ε <;> exact ⟨hν, hnext, hstrip, adjacent_content_bound ν hν, hindef⟩

/-- Every permitted reversal has an independently obtained lowest type
of the same original representation. Every directional witness for the
exact pullback form satisfying the outer rows transfers to its first
noncompact level. No whole-Levi occurrence, norm, minimum or grading
assertion is assumed. -/
theorem contentTransform_lemma42_permitted_reversal_transfer
    (hI : I.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate) (S : Factors)
    (U : UnitarySignatureContext (P₁) p q) (hγ : U.conjugation = Γ₁)
    (hstandard : (contentLocalNativeUnitaryMatrixCoordinates c a ha U hγ).IsStandard)
    (hrev : U.ParallelogramReversalStatement)
    (d : UnitaryBlockDatum p q) (k : Fin d.length) (hd : d.IsValid)
    (hk : (d.block k).IsParallelogram) (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (e : U.representation d ≅ S.Y) (hx : ∀ t, (d.block k).exponent t ≠ 0) :
    let ν := contentLocalReversedRow c a d k μ
    let HY := contentTransformUnitaryForm μ hμ F hmono hodd hs C X I h23 a ha S U hγ
    ∃ (θ : CompactType (compactLeviCoordinateAlgebra (p + q) (c₁) ⊗[ℝ]
        compactLeviCoordinateAlgebra r (c ∘ (Axes).symm ∘ Sum.inr)))
      (f : U.representation (d.reversed k) ≅ S.Y),
      C.IsLeviLowest (T) (originalContentLocalProductLeviType c a ha θ) (ζ ν) ∧
      (∃ δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)),
        (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
          (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))) ∧
        (originalNativeCompactWeightData (n + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ) ∧
      absoluteSites ν = absoluteSites μ ∧ F ∘ signedContent ν = c ∧ Antitone ν ∧
      ∀ ε i j, U.PositiveOn (d.reversed k) (HY.pullback f.hom) (d.reversed k).lowestWeight →
        U.DirectionalWitness (d.reversed k) (HY.pullback f.hom) ε i j →
        IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε
          (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)) →
        OriginalLemma42Conclusion X H ν ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j) := by
  intro ν HY
  obtain ⟨θ, hmin, hXlow, habs, hν⟩ := contentTransformSelectedLevi_actual_reversed_base
    (n + 1) μ hμ F hmono hodd hs C X I h23 a ha hI S U hγ hstandard hrev d k hd hk hlocal e hx
  have hgrading := (contentTransformReversedRow_sites_and_grading μ hμ F hmono hodd a ha d k hd hk hlocal).2
  obtain ⟨f, _, hpiff, hwiff⟩ := U.actualModule_permitted_reversal S.Y HY
    (contentLocalNativeUnitaryMatrixCoordinates c a ha U hγ) hstandard.2.2 hrev d k hd hk hx e
  have hcompact : ∀ κ hκ, (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight
      (U.compactType κ hκ) κ := by
    intro κ hκ
    exact Eq.mp (congrArg (fun K : UnitaryCompactCoordinates (compactLeviCoordinateAlgebra (p + q) (c₁)) p q ↦
      K.HasHighestWeight (U.compactType κ hκ) κ)
      (contentLocalNativeUnitaryMatrixCoordinates_compact c a ha U hγ)) (hstandard.1.1 κ hκ)
  have hνlocal : contentLocalTwistedWeight c a ν = (d.reversed k).lowestWeight :=
    contentLocalReversedRow_twistedWeight c a d k ha μ hlocal
  have hout : ∀ i, |c i| ≠ a → ν i = μ i := by
    intro i hi
    apply contentLocalReversedRow_outside_level c a d k μ i
    · exact fun h ↦ hi ((congrArg abs h).trans (abs_of_pos ha))
    · exact fun h ↦ hi (by simpa only [abs_neg, abs_of_pos ha] using congrArg abs h)
  refine ⟨θ, f, hmin, hXlow, habs, hgrading, hν, ?_⟩
  intro ε i j hp hw hrows
  have hpY : U.PositiveOnModule S.Y HY (contentLocalTwistedWeight c a ν) :=
    Eq.mpr (congrArg (fun κ ↦ U.PositiveOnModule S.Y HY κ) hνlocal) (hpiff.mp hp)
  have hwY : U.DirectionalWitnessOnModule S.Y HY (contentLocalTwistedWeight c a ν) ε i j :=
    Eq.mpr (congrArg (fun κ ↦ U.DirectionalWitnessOnModule S.Y HY κ ε i j) hνlocal)
      ((hwiff ε i j).mp hw)
  exact contentTransform_lemma42_shifted_directional_transfer μ hμ F hmono hodd hs C X I h23 a ha
    hI H hH S U hγ hcompact ν hν hgrading hout (originalContentLocalProductLeviType c a ha θ)
    hmin ε i j hpY hwY hrows

end ClassicalFPP.SectionFour

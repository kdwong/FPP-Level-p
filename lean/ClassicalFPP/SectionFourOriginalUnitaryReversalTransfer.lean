import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourOriginalUnitaryWitnessTypes
import ClassicalFPP.SectionFourOriginalLocalReversalTransfer

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- A horizontal two-strip in the specified direction. -/
def reversalDirectionalStrip {m : ℕ} (ε : UnitaryDirection)
    (row₀ row₁ : Fin m → ℤ) : Prop :=
  match ε with
  | .plus => IsHorizontalTwoStrip row₀ row₁
  | .minus => IsHorizontalTwoStrip row₁ row₀

variable {n : ℕ}
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification

set_option maxHeartbeats 1850000 in
/-- A witness on the reversed lowest weight of the same actual unitary
factor transfers to the same original representation. The actual full
Levi minimum follows from the proved local reversal norm identity. -/
theorem original_lemma42_reversed_actual_unitary_transfer
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).IsIrreducible)
    (hlowδ : (originalNativeCompactWeightData (n + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ)
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))
    (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet (signedContent μ) a).card
      (contentLevelIndexSet (signedContent μ) (-a)).card) (k : Fin d.length) :
    let D := originalNativeCompactWeightData (n + 1)
    let C := originalContentBottomLayerCartan (n + 1) μ hμ hc
    let Q := originalContentParabolic (n + 1) μ hμ hc
    let I := originalContentBottomLayerInput (n + 1) μ hμ hc X δ hX hlowδ hδ
    let Z := (I).selectedLevi h23
    let χ := originalCommonDeterminantCharacter (n + 1) μ
    let T := pairCharacterTwist χ (Z).inducing
    let c := signedContent μ
    let ζ := originalContentTwistedWeight (n + 1) μ hμ hc (C)
    let p := (contentLevelIndexSet c a).card
    let q := (contentLevelIndexSet c (-a)).card
    let r := (contentLocalComplementSet c a).card
    let Axes := contentLocalProductAxes c a ha
    let c₁ := c ∘ (Axes).symm ∘ Sum.inl
    let c₂ := c ∘ (Axes).symm ∘ Sum.inr
    let A₁ := compactLeviCoordinateAlgebra (p + q) (c₁)
    let A₂ := compactLeviCoordinateAlgebra r (c₂)
    let P₁ := originalGradedLeviPair (p + q) (c₁)
    let P₂ := originalGradedLeviPair r (c₂)
    let Bfull := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) c
    let Bprod := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
    let Φ := contentLocalProductComplexHopfEquiv c a ha
    let η := (fun i : Fin r ↦ originalNativeCompactWeightCoordinates (n + 1)
      (ζ μ) ((Axes).symm (.inr i)))
    let ν := contentLocalReversedRow c a d k μ
    ∀ (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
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
    (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hpos : F.PositiveOnModule Y HY (contentLocalTwistedWeight c a ν))
    (hwit : F.DirectionalWitnessOnModule Y HY (contentLocalTwistedWeight c a ν) ε i j)
    (hrows : IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε
      (contentLevelIndex c a i) (contentNegativeLevelIndex c a j))),
    let ν₁ := unfoldedDirectionalWeight ν ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)
    Antitone ν ∧
    (∃ δ' : CompactType (compactSymplecticCoordinateAlgebra (n + 1)),
      (D).IsHighestWeight δ' (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))) ∧
      (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ') ∧
    absoluteSites ν = absoluteSites μ ∧ signedContent ν = c ∧
    Antitone ν₁ ∧
    reversalDirectionalStrip ε ν ν₁ ∧
    (∀ s : Fin n, signedContent μ s.castSucc - signedContent μ s.succ ≤
      (μ s.castSucc : ℝ) - μ s.succ + 1) ∧
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (D) X) := by
  intro D C Q I Z χ T c ζ p q r Axes c₁ c₂ A₁ A₂ P₁ P₂ Bfull Bprod Φ η ν
  intro H hH b hb F hcompact Y W HY HW hW hHW E hform σ hσ w hw hd hk hlocal ε i j hpos hwit hrows ν₁
  have hout := contentLocalReversedRow_outside_abs_level c a d k ha μ
  obtain ⟨_, _, θ₀, θ₁, _, _, ho₀, _, hh₀, hh₁, u, v, hu, hv, hs, _⟩ :=
    originalUnitary_directional_witness_types (n + 1) μ hμ hc (C) a ha F hcompact Y W HY HW hW hHW
      (T).coaction E b.toForm hform σ hσ w hw ν hout ε i j hpos hwit
  let τ₀ := originalContentLocalProductLeviType c a ha θ₀
  let τ₁ := originalContentLocalProductLeviType c a ha θ₁
  have hh₀' := Eq.mp (congrArg (fun ξ : (C).Weight ↦ (C).IsLeviHighestWeight τ₀ ξ)
    (originalContentTwistedWeight_selected (n + 1) μ hμ hc (C) (Z) rfl ν)) hh₀
  have hh₁' := Eq.mp (congrArg (fun ξ : (C).Weight ↦ (C).IsLeviHighestWeight τ₁ ξ)
    (originalContentTwistedWeight_selected (n + 1) μ hμ hc (C) (Z) rfl
      (unfoldedDirectionalWeight ν ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)))) hh₁
  obtain ⟨hlow, hδ', hsites, hcontents, hν⟩ :=
    original_lemma42_local_reversal_of_occurrence μ hμ hc X δ hX hlowδ hδ h23
      a ha d k hd hk hlocal τ₀ ho₀ hh₀'
  have hp : 0 < signedContent ν (contentLevelIndex c a i) := by
    rw [hcontents]
    exact lt_of_lt_of_eq ha (contentLevelIndex_level c a i).symm
  have hn : signedContent ν (contentNegativeLevelIndex c a j) < 0 := by
    rw [hcontents]
    exact lt_of_eq_of_lt (contentNegativeLevelIndex_level c a j) (neg_neg_of_pos ha)
  have ht := original_lemma42_compact_transfer μ hμ hc X δ hX hlowδ hδ h23 H hH b hb
    ν ε (contentLevelIndex c a i) (contentNegativeLevelIndex c a j) hp hn hrows τ₀ τ₁
    hlow hh₁' ⟨u, hu⟩ ⟨v, hv⟩ hs
  refine ⟨hν, hδ', hsites, hcontents, ht.2.1, ?_, ht.2.2.2⟩
  cases ε <;> exact ht.2.2.1

#print axioms original_lemma42_reversed_actual_unitary_transfer

end ClassicalFPP.SectionFour

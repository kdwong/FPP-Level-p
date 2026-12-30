import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourContentTransformUnitaryNormalization
import ClassicalFPP.SectionFourContentTransformShiftedDirectionalTransfer
import ClassicalFPP.SectionFourCoarseUnitaryNoWitness

/-! Ambient positivity excludes actual unitary directional witnesses. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem positive_excludes_indefinite {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (U : Submodule ℂ V)
    (hp : ∀ v ∈ U, v ≠ 0 → 0 < (B v v).re) : ¬IndefiniteOn B U := by
  rintro ⟨_, _, v, hv, _, hn⟩
  have hv0 : v ≠ 0 := by
    intro he
    simpa [he] using hn
  exact (not_lt_of_ge (le_of_lt (hp v hv hv0))) hn

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation]

/-- One actual factor form excludes witnesses for the prescribed datum and
all permitted reversals, each with the same original outer row condition. -/
def UnitaryContentLevelWitnessExclusion {n : ℕ} (s : Fin (n + 1) → ℝ) (a : ℝ)
    (F : UnitarySignatureContext P (contentLevelIndexSet s a).card (contentLevelIndexSet s (-a)).card)
    (Y : Representations.{u} P) (B : Y.InvariantHermitianForm F.conjugation)
    (d : UnitaryBlockDatum (contentLevelIndexSet s a).card (contentLevelIndexSet s (-a)).card)
    (e : F.representation d ≅ Y) (μ : Fin (n + 1) → ℤ) : Prop :=
  UnitaryPrescribedLowestPositivity F Y B d ∧
    UnitaryNoWitnessOnOuterRows F d (B.pullback e.hom) μ
      (contentLevelIndex s a) (contentNegativeLevelIndex s a) ∧
    ∀ k : Fin d.length, (d.block k).IsParallelogram →
      (∀ t, (d.block k).exponent t ≠ 0) →
      ∃ f : F.representation (d.reversed k) ≅ Y,
        F.PositiveOn (d.reversed k) (B.pullback f.hom) (d.reversed k).lowestWeight ∧
        UnitaryNoWitnessOnOuterRows F (d.reversed k) (B.pullback f.hom)
          (contentLocalReversedRow s a d k μ)
          (contentLevelIndex s a) (contentNegativeLevelIndex s a)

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

set_option allowUnsafeReducibility true in
attribute [local reducible] LeviTensorFactors.realScale

set_option Elab.async false in
set_option maxHeartbeats 5200000 in
/-- Ambient first-level positivity excludes all directional witnesses
whose rows are dominant in the original group, for the actual chosen
factor and for every permitted reversal in the same representation. -/
theorem contentTransformSelectedLevi_positive_no_outer_witness
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (hI : I.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (S : Factors) (U : UnitarySignatureContext (P₁) p q) (hγ : U.conjugation = Γ₁)
    (hstandard : (contentLocalNativeUnitaryMatrixCoordinates c a ha U hγ).IsStandard)
    (hrev : U.ParallelogramReversalStatement)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (e : U.representation d ≅ S.Y) :
    ∃ (scale : ℝ) (hscale : scale ≠ 0), (scale = 1 ∨ scale = -1) ∧
      let Spos := S.realScale scale hscale
      let HY := contentTransformUnitaryForm μ hμ F hmono hodd hs C X I h23 a ha Spos U hγ
      TensorFormIdentity S.E S.b.toForm Spos.HY.toForm Spos.HW.toForm ∧
        UnitaryContentLevelWitnessExclusion c a U S.Y HY d e μ := by
  have hcompact : ∀ η hη, (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight
      (U.compactType η hη) η := by
    intro η hη
    exact Eq.mp (congrArg (fun K : UnitaryCompactCoordinates
      (compactLeviCoordinateAlgebra (p + q) (c₁)) p q ↦
      K.HasHighestWeight (U.compactType η hη) η)
      (contentLocalNativeUnitaryMatrixCoordinates_compact c a ha U hγ)) (hstandard.1.1 η hη)
  refine Exists.elim (contentTransformSelectedLevi_unitary_positive_normalization
      (n + 1) μ hμ F hmono hodd hs C X I h23 a ha H hH hpos hI S U hγ hcompact
      (contentLocalNativeUnitaryMatrixCoordinates c a ha U hγ) hstandard.2.2 hrev d hd hlocal e)
    fun scale hnormalized ↦ ?_
  refine Exists.elim hnormalized fun hscale hscaled ↦ ?_
  let Spos := S.realScale scale hscale
  let HY := contentTransformUnitaryForm μ hμ F hmono hodd hs C X I h23 a ha Spos U hγ
  have hforms : contentTransformUnitaryFactorForm (n + 1) μ hμ F hmono hodd hs C X I h23 a ha Spos U hγ = HY := rfl
  have hnorm' : UnitaryPrescribedLowestPositivity U S.Y HY d :=
    Eq.mp (congrArg (fun B : S.Y.InvariantHermitianForm U.conjugation ↦
      UnitaryPrescribedLowestPositivity U S.Y B d) hforms) hscaled.2.2
  have hn := positive_excludes_indefinite H.toForm
    (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X) hpos
  refine ⟨scale, hscale, hscaled.1, hscaled.2.1, hnorm', ?_, ?_⟩
  · intro ε i j hrows hwit
    have hpY := Eq.mpr (congrArg (U.PositiveOnModule S.Y HY) hlocal) hnorm'.2.1
    have hwY := (U.directionalWitnessOnModule_pullback_pairIso_iff e HY d.lowestWeight ε i j).mp hwit
    have hwY' := Eq.mpr (congrArg
      (fun η ↦ U.DirectionalWitnessOnModule S.Y HY η ε i j) hlocal) hwY
    exact hn (contentTransform_lemma42_directional_transfer μ hμ F hmono hodd hs C X I h23 a ha
      hI H hH Spos U hγ hcompact ε i j hpY hwY' hrows).2.2.2
  · intro k hk hx
    obtain ⟨_, f, _, _, _, _, _, htransfer⟩ := contentTransform_lemma42_permitted_reversal_transfer
      μ hμ F hmono hodd hs C X I h23 a ha hI H hH Spos U hγ hstandard hrev d k hd hk hlocal e hx
    refine Exists.elim (hnorm'.2.2 k hk hx) fun g hg ↦ ?_
    have hpY := (U.positiveOnModule_pullback_pairIso_iff g HY _).mp hg
    have hp := (U.positiveOnModule_pullback_pairIso_iff f HY _).mpr hpY
    refine ⟨f, hp, ?_⟩
    intro ε i j hrows hwit
    exact hn (htransfer ε i j hp hwit hrows).2.2.2.2

end ClassicalFPP.SectionFour

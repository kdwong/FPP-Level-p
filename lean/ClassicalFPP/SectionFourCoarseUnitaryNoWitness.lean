import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourCoarseLemma42
import ClassicalFPP.SectionFourCoarseUnitaryNormalization
import ClassicalFPP.SectionFourCoarseDirectionalRows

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

/-- No directional negative type satisfying the original outer row inequalities. -/
def UnitaryNoWitnessOnOuterRows {p q n : ℕ} (F : UnitarySignatureContext P p q)
    (d : UnitaryBlockDatum p q) (B : (F.representation d).InvariantHermitianForm F.conjugation)
    (μ : Fin (n + 1) → ℤ) (top : Fin p → Fin (n + 1)) (bottom : Fin q → Fin (n + 1)) : Prop :=
  ∀ ε i j, IsFoldedRowDominant μ (unfoldedDirectionalWeight μ ε (top i) (bottom j)) →
    ¬F.DirectionalWitness d B ε i j

/-- One actual factor form excludes witnesses for the prescribed datum and
all permitted reversals, each with the same original outer row condition. -/
def UnitaryOuterWitnessExclusion {n : ℕ} (s : Fin (n + 1) → ℝ)
    (F : UnitarySignatureContext P (contentLevelIndexSet s 1).card (contentLevelIndexSet s (-1)).card)
    (Y : Representations.{u} P) (B : Y.InvariantHermitianForm F.conjugation)
    (d : UnitaryBlockDatum (contentLevelIndexSet s 1).card (contentLevelIndexSet s (-1)).card)
    (e : F.representation d ≅ Y) (μ : Fin (n + 1) → ℤ) : Prop :=
  UnitaryPrescribedLowestPositivity F Y B d ∧
    UnitaryNoWitnessOnOuterRows F d (B.pullback e.hom) μ
      (contentLevelIndex s 1) (contentNegativeLevelIndex s 1) ∧
    ∀ k : Fin d.length, (d.block k).IsParallelogram →
      (∀ t, (d.block k).exponent t ≠ 0) →
      ∃ f : F.representation (d.reversed k) ≅ Y,
        F.PositiveOn (d.reversed k) (B.pullback f.hom) (d.reversed k).lowestWeight ∧
        UnitaryNoWitnessOnOuterRows F (d.reversed k) (B.pullback f.hom)
          (contentLocalReversedRow s 1 d k μ)
          (contentLevelIndex s 1) (contentNegativeLevelIndex s 1)

attribute [local instance] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
  (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
  (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
  (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).IsIrreducible)
  (hlowδ : (originalNativeCompactWeightData (n + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ)
  (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
    (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))
set_option backward.isDefEq.respectTransparency.types true

local notation "C" => coarseContentBottomLayerCartan (n + 1) μ hμ hc
local notation "I" => coarseContentBottomLayerInput (n + 1) μ hμ hc X δ hX hlowδ hδ
local notation "s" => signContentGrading (signedContent μ)
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
local notation "Axes" => contentLocalProductAxes s 1 zero_lt_one
local notation "c₁" => s ∘ (Axes).symm ∘ Sum.inl
local notation "P₁" => originalGradedLeviPair (p + q) (c₁)
local notation "Γ₁" => originalGradedLeviPairConjugation (p + q) (c₁)
local notation "Factors" => CoarseSelectedLeviFactors (n + 1) μ hμ hc (C) X (I) h23

private theorem coarseNoWitness_forms_eq (S : Factors)
    (F : UnitarySignatureContext (P₁) p q) (hγ : F.conjugation = Γ₁) :
    coarseUnitaryFactorForm (n + 1) μ hμ hc (C) X (I) h23 S F hγ =
      coarseLemma42_unitaryForm X μ hμ hc δ hX hlowδ hδ h23 S F hγ := rfl

set_option allowUnsafeReducibility true in
attribute [local reducible] LeviTensorFactors.realScale

set_option Elab.async false in
set_option maxHeartbeats 5200000 in
/-- Ambient first-level positivity gives a single reciprocal factor
normalization excluding all original and permitted reversed witnesses
which satisfy the genuine outer row inequalities. -/
theorem coarseSelectedLevi_positive_no_outer_witness
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (S : Factors) (F : UnitarySignatureContext (P₁) p q) (hγ : F.conjugation = Γ₁)
    (hcompact : ∀ weight hweight,
      (contentLocalNativeUnitaryCompactCoordinates s 1 zero_lt_one).HasHighestWeight
        (F.compactType weight hweight) weight)
    (M : UnitaryMatrixCoordinates F) (hM : M.RealizesBlockData)
    (hrev : F.ParallelogramReversalStatement)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hlocal : contentLocalTwistedWeight s 1 μ = d.lowestWeight)
    (e : F.representation d ≅ S.Y) :
    ∃ (scale : ℝ) (hscale : scale ≠ 0), (scale = 1 ∨ scale = -1) ∧
      let Spos := S.realScale scale hscale
      let HY := coarseLemma42_unitaryForm X μ hμ hc δ hX hlowδ hδ h23 Spos F hγ
      TensorFormIdentity S.E S.b.toForm Spos.HY.toForm Spos.HW.toForm ∧
        UnitaryOuterWitnessExclusion s F S.Y HY d e μ := by
  refine Exists.elim (coarseSelectedLevi_unitary_positive_normalization (n + 1) μ hμ hc (C) X (I) h23
      H hH hpos rfl S F hγ hcompact M hM hrev d hd hlocal e)
    fun scale hnormalized ↦ ?_
  refine Exists.elim hnormalized fun hscale hscaled ↦ ?_
  let Spos := S.realScale scale hscale
  let HY := coarseLemma42_unitaryForm X μ hμ hc δ hX hlowδ hδ h23 Spos F hγ
  have hnorm' : UnitaryPrescribedLowestPositivity F S.Y HY d :=
    Eq.mp (congrArg (fun B : S.Y.InvariantHermitianForm F.conjugation ↦
      UnitaryPrescribedLowestPositivity F S.Y B d)
      (coarseNoWitness_forms_eq X μ hμ hc δ hX hlowδ hδ h23 Spos F hγ)) hscaled.2.2
  have htransferAll :=
    coarse_lemma42_transfer_factors X μ hμ hc δ hX hlowδ hδ h23 H hH Spos F hγ hcompact
  have hn := positive_excludes_indefinite H.toForm
    (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X) hpos
  refine ⟨scale, hscale, hscaled.1, hscaled.2.1, hnorm', ?_, ?_⟩
  · intro ε i j hrows hwit
    have hpY := Eq.mpr (congrArg (F.PositiveOnModule S.Y HY) hlocal) hnorm'.2.1
    have hwY := (F.directionalWitnessOnModule_pullback_pairIso_iff e HY d.lowestWeight ε i j).mp hwit
    have hwY' := Eq.mpr (congrArg
      (fun weight ↦ F.DirectionalWitnessOnModule S.Y HY weight ε i j) hlocal) hwY
    exact hn (htransferAll.1 ε i j hpY hwY' hrows).2.2.2.2
  · intro k hk hx
    obtain ⟨f, _, htransfer⟩ := (htransferAll.2 M hM hrev d k hd hk hlocal e).2 hx
    refine Exists.elim (hnorm'.2.2 k hk hx) fun g hg ↦ ?_
    have hpY := (F.positiveOnModule_pullback_pairIso_iff g HY _).mp hg
    have hp := (F.positiveOnModule_pullback_pairIso_iff f HY _).mpr hpY
    refine ⟨f, hp, ?_⟩
    intro ε i j hrows hwit
    exact hn (htransfer ε i j hp hwit hrows).2.2.2.2

end ClassicalFPP.SectionFour

import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourSymplecticTheorem23
import ClassicalFPP.SectionFourLeviTensorFactors
import ClassicalFPP.SectionFourOriginalProductHighestFactors
import ClassicalFPP.SectionFourOriginalUnitaryTransfer
import ClassicalFPP.SectionFourOriginalUnitaryReversedBase
import ClassicalFPP.SectionFourActualUnitaryPredicateTransport

/-! The original Lemma 4.2, including independent permitted reversals. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData

/-- Equal real conjugations give the same invariant Hermitian forms. -/
def formOfConjugationEq
    {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
    {Y : Representations P} {γ γ' : PairConjugation P}
    (h : γ = γ') (H : Y.InvariantHermitianForm γ') :
    Y.InvariantHermitianForm γ := h.symm ▸ H

theorem formOfConjugationEq_toForm
    {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
    {Y : Representations P} {γ γ' : PairConjugation P}
    (h : γ = γ') (H : Y.InvariantHermitianForm γ') :
    (formOfConjugationEq h H).toForm = H.toForm := by
  cases h
  rfl

private theorem lemma42_local_separated {m : ℕ} (c : Fin m → ℝ)
    (a : ℝ) (ha : 0 < a)
    (i : Fin ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card))
    (j : Fin (contentLocalComplementSet c a).card) :
    c ((contentLocalProductAxes c a ha).symm (.inl i)) ≠
      c ((contentLocalProductAxes c a ha).symm (.inr j)) := by
  intro he
  exact contentLocalProductAxes_abs_disjoint c a ha i j (congrArg abs he)

variable {n : ℕ}
private local instance lemma42RealKilling (m : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance lemma42ComplexKilling (m : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

/-- The restriction of the prescribed twisted weight to the spectator axes. -/
def originalLemma42_spectatorWeight
    {m : ℕ} (ν : Fin m → ℤ) (hν : Antitone ν) (hcν : signedContent ν ≠ 0)
    (a₀ : ℝ) (ha₀ : 0 < a₀) :
    Fin ((contentLocalComplementSet (signedContent ν) a₀).card) → ℂ :=
  fun i ↦ originalNativeCompactWeightCoordinates m
    (originalContentTwistedWeight m ν hν hcν (originalContentBottomLayerCartan m ν hν hcν) ν)
    ((contentLocalProductAxes (signedContent ν) a₀ ha₀).symm (.inr i))

/-- Occurrence of a compact type with a nonzero native highest vector of the prescribed weight. -/
def HasNativeSpectatorWeight {m : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]
    (c₀ : Fin m → ℝ)
    (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m c₀) U)
    (α : Fin m → ℂ) : Prop :=
  ∃ σ : CompactType (compactLeviCoordinateAlgebra m c₀),
    σ.Occurs (A₀ := (compactLeviCoordinateAlgebra m c₀ : Type)) (V := U) d ∧
      ∃ w : Fin σ.dim → ℂ, OriginalNativeMatrixHighestVector c₀ σ.action α w

set_option backward.isDefEq.respectTransparency.types true

variable (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)

/-- The ambient dominance, horizontal strip, adjacent-content bound,
and indefinite first noncompact level associated with a directional change. -/
def OriginalLemma42Conclusion (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X)
    (ν : Fin (n + 1) → ℤ) (ε : UnitaryDirection) (i j : Fin (n + 1)) : Prop :=
  Antitone ν ∧ Antitone (unfoldedDirectionalWeight ν ε i j) ∧
    (match ε with
      | .plus => IsHorizontalTwoStrip ν (unfoldedDirectionalWeight ν ε i j)
      | .minus => IsHorizontalTwoStrip (unfoldedDirectionalWeight ν ε i j) ν) ∧
    (∀ s : Fin n, signedContent ν s.castSucc - signedContent ν s.succ ≤
      (ν s.castSucc : ℝ) - ν s.succ + 1) ∧
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X)

variable (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
  (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).IsIrreducible)
  (hlowδ : (originalNativeCompactWeightData (n + 1)).IsLowest (A₀ := (compactSymplecticCoordinateAlgebra (n + 1) : Type)) (g₀ := LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) (P := originalSymplecticCartanPair (n + 1)) (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ)
  (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight (A₀ := (compactSymplecticCoordinateAlgebra (n + 1) : Type)) (g₀ := LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) (P := originalSymplecticCartanPair (n + 1)) δ
    (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (A₀ := (compactSymplecticCoordinateAlgebra (n + 1) : Type)) (g₀ := LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) (originalSymplecticCartanPair (n + 1)))

set_option backward.isDefEq.respectTransparency.types true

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
local notation "Γ₁" => originalGradedLeviPairConjugation (p + q) (c₁)
local notation "Γ₂" => originalGradedLeviPairConjugation r (c₂)
local notation "Bfull" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) c
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Φ" => contentLocalProductComplexHopfEquiv c a ha
local notation "η" => originalLemma42_spectatorWeight μ hμ hc a ha

/-- The preceding factorization for the selected determinant twist,
with the original Levi, original real conjugation, and actual module fixed. -/
abbrev OriginalLemma42Factors :=
  LeviTensorFactors c (Axes) (lemma42_local_separated c a ha)
    ((Q).leviPairConjugation (C).realAdjoint) (T)

local notation "Factors" => OriginalLemma42Factors X μ hμ hc δ hX hlowδ hδ h23 a ha

/-- The supplied Theorem 2.3 and the proved original Levi product
decomposition produce the actual tensor factors and their exact form. -/
theorem original_lemma42_factors_exist
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate) : Nonempty (Factors) := by
  obtain ⟨b, hb⟩ := originalSelectedLevi_exists_twisted_form μ hμ hc (C) (I) h23 H hH
  have hTirr : (T).IsIrreducible := pairCharacterTwist_irreducible χ (Z).inducing (Z).irreducible
  have hTfin : HasFiniteMultiplicities (T).coaction :=
    pairCharacterTwist_hasFiniteMultiplicities χ (Z).inducing ((Z).inducing.admissible (Z).harishChandra)
  obtain ⟨K, hK⟩ := exists_originalContentLeviForm (n + 1) μ hμ hc (C).realAdjoint (T) b
  exact LeviTensorFactors.nonempty_of_form c (Axes) (lemma42_local_separated c a ha)
    ((Q).leviPairConjugation (C).realAdjoint) (T) (contentLocalProductAxes_abs_disjoint c a ha)
    hTirr hTfin b hb K hK

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 120000 in
/-- The spectator is extracted from the prescribed lowest compact type
of the original determinant twist, with its original restricted weight. -/
theorem original_lemma42_prescribed_spectator
    {U₁ U₂ : Type} [AddCommGroup U₁] [Module ℂ U₁] [AddCommGroup U₂] [Module ℂ U₂]
    (d₁ : RationalRepresentation A₁ U₁) (d₂ : RationalRepresentation A₂ U₂)
    (E : letI := productRationalTensor d₁ d₂
      letI := corestrictRationalComodule («C» := Bfull) («D» := Bprod)
        (Φ).toBialgHom.toCoalgHom (T).coaction
      Hom ℂ Bprod (U₁ ⊗[ℂ] U₂) (T).V)
    (hE : Function.Bijective E) :
    HasNativeSpectatorWeight (c₂) d₂ (η) := by
  let θ := characterTwistLeviType (χ).value (Z).lowestType
  have hlow := (original_commonTwist_lowest_iff (n + 1) μ hμ hc (C)
    (Z).inducing (Z).irreducible (Z).lowestType (Z).lowestWeight).mpr (Z).lowest
  have he := originalContentTwistedWeight_selected (n + 1) μ hμ hc (C) (Z) rfl μ
  simp only [sub_self, add_zero] at he
  have hh : (C).IsLeviHighestWeight θ (ζ μ) :=
    Eq.mpr (congrArg (fun ξ : (C).Weight ↦ (C).IsLeviHighestWeight θ ξ) he) hlow.2.1
  obtain ⟨τ, σ, _, _, hσ, _, w, hw⟩ :=
    originalContentLocal_prescribed_spectator (U := U₁) (W := U₂) (V := (T).V) (n + 1) μ hμ hc (C) a ha
      (compactLeviRealPointHom (p + q) (c₁)) (compactLeviRealPointHom r (c₂))
      (compactLeviRealPointHom_separating (p + q) (c₁))
      (compactLeviRealPointHom_separating r (c₂))
      d₁ d₂ (T).coaction E hE θ (ζ μ) hh hlow.1
  exact ⟨σ, hσ, w, hw⟩

/-- The factor form expressed using a supplied unitary realization of
the same full real pair has exactly the original factor-form values. -/
def originalLemma42_unitaryForm (S : Factors)
    (F : UnitarySignatureContext (P₁) p q) (hγ : F.conjugation = Γ₁) :
    S.Y.InvariantHermitianForm F.conjugation := formOfConjugationEq hγ S.HY

theorem originalLemma42_unitaryForm_toForm (S : Factors)
    (F : UnitarySignatureContext (P₁) p q) (hγ : F.conjugation = Γ₁) :
    (originalLemma42_unitaryForm X μ hμ hc δ hX hlowδ hδ h23 a ha S F hγ).toForm =
      S.HY.toForm := formOfConjugationEq_toForm hγ S.HY

/-- Independent reversal means an actual lowest type in the original
twisted Levi and a corresponding lowest type of the same ambient module. -/
def OriginalLemma42ReversedLowest (ν : Fin (n + 1) → ℤ) : Prop :=
  (∃ τ : LeviCompactType Bfull, (C).IsLeviLowest (T) τ (ζ ν)) ∧
  (∃ δ' : CompactType (compactSymplecticCoordinateAlgebra (n + 1)),
    (D).IsHighestWeight (A₀ := (compactSymplecticCoordinateAlgebra (n + 1) : Type)) (g₀ := LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) (P := originalSymplecticCartanPair (n + 1)) δ' (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))) ∧
    (D).IsLowest (A₀ := (compactSymplecticCoordinateAlgebra (n + 1) : Type)) (g₀ := LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) (P := originalSymplecticCartanPair (n + 1)) (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ') ∧
  absoluteSites ν = absoluteSites μ ∧ signedContent ν = c ∧ Antitone ν

/-- The two transfer assertions for actual tensor factors. The chosen
block alone is required to have nonzero paired exponents. The reversed
lowest assertion precedes every directional or sign hypothesis. -/
def OriginalLemma42Transfer (S : Factors) (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) : Prop :=
  ∀ (F : UnitarySignatureContext (P₁) p q) (hγ : F.conjugation = Γ₁),
    (∀ η₀ hη₀, (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight
      (F.compactType η₀ hη₀) η₀) →
    let HYF := originalLemma42_unitaryForm X μ hμ hc δ hX hlowδ hδ h23 a ha S F hγ
    (∀ (ε : UnitaryDirection) (i : Fin p) (j : Fin q),
      F.PositiveOnModule S.Y HYF (contentLocalTwistedWeight c a μ) →
      F.DirectionalWitnessOnModule S.Y HYF (contentLocalTwistedWeight c a μ) ε i j →
      IsFoldedRowDominant μ (unfoldedDirectionalWeight μ ε
        (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)) →
      OriginalLemma42Conclusion X H μ ε
        (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)) ∧
    (∀ (M : UnitaryMatrixCoordinates F), M.RealizesBlockData →
      F.ParallelogramReversalStatement →
      ∀ (d : UnitaryBlockDatum p q) (k : Fin d.length),
        d.IsValid → (d.block k).IsParallelogram →
        contentLocalTwistedWeight c a μ = d.lowestWeight →
        (F.representation d ≅ S.Y) →
        (Nonempty (F.representation (d.reversed k) ≅ S.Y) ↔
          ∀ t, (d.block k).exponent t ≠ 0) ∧
        ((∀ t, (d.block k).exponent t ≠ 0) →
        let ν := contentLocalReversedRow c a d k μ
        ∃ f : F.representation (d.reversed k) ≅ S.Y,
          OriginalLemma42ReversedLowest X μ hμ hc δ hX hlowδ hδ h23 ν ∧
          ∀ (ε : UnitaryDirection) (i : Fin p) (j : Fin q),
            F.PositiveOn (d.reversed k) (HYF.pullback f.hom) (d.reversed k).lowestWeight →
            F.DirectionalWitness (d.reversed k) (HYF.pullback f.hom) ε i j →
            IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε
              (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)) →
            OriginalLemma42Conclusion X H ν ε
              (contentLevelIndex c a i) (contentNegativeLevelIndex c a j)))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 300000 in
/-- Complete original Lemma 4.2 under its supplied Theorem 2.3 and
unitary input. The tensor factors and prescribed spectator are derived;
no compact occurrence, highest-vector, minimum, or Pieri occurrence is
assumed for the full Levi. -/
theorem original_lemma42
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate) :
    (∀ s : Fin n, signedContent μ s.castSucc - signedContent μ s.succ ≤
      (μ s.castSucc : ℝ) - μ s.succ + 1) ∧
    ∃ S : OriginalLemma42Factors X μ hμ hc δ hX hlowδ hδ (symplecticTheorem23 (n + 1)) a ha,
      OriginalLemma42Transfer X μ hμ hc δ hX hlowδ hδ (symplecticTheorem23 (n + 1)) a ha S H := by
  have hsel := symplecticTheorem23 (n + 1)
  let selected := (I).selectedLevi hsel
  let twist := pairCharacterTwist χ selected.inducing
  refine ⟨adjacent_content_bound μ hμ, ?_⟩
  obtain ⟨S⟩ := original_lemma42_factors_exist X μ hμ hc δ hX hlowδ hδ hsel a ha H hH
  obtain ⟨σ, hσ, w, hw⟩ :=
    original_lemma42_prescribed_spectator X μ hμ hc δ hX hlowδ hδ hsel a ha
      S.Y.coaction S.W.coaction S.E S.E_bijective
  dsimp only [originalLemma42_spectatorWeight] at hw
  refine ⟨S, ?_⟩
  intro F hγ hcompact
  let HYF := originalLemma42_unitaryForm X μ hμ hc δ hX hlowδ hδ hsel a ha S F hγ
  have hHYF : HYF.toForm = S.HY.toForm :=
    originalLemma42_unitaryForm_toForm X μ hμ hc δ hX hlowδ hδ hsel a ha S F hγ
  letI := productRationalTensor S.Y.coaction S.W.coaction
  letI := corestrictRationalComodule («C» := Bfull) («D» := Bprod)
    (compactLeviProductComplexHopfEquiv c (Axes) (lemma42_local_separated c a ha)).toBialgHom.toCoalgHom
    twist.coaction
  have hform : ∀ y w, S.b.toForm (S.E (y ⊗ₜ[ℂ] w)) (S.E (y ⊗ₜ[ℂ] w)) =
      HYF.toForm y y * S.HW.toForm w w := by
    intro y w
    exact (S.E_form y y w w).trans
      (congrArg (fun B : S.Y.V →ₗ⋆[ℂ] S.Y.V →ₗ[ℂ] ℂ ↦
        B y y * S.HW.toForm w w) hHYF).symm
  constructor
  · intro ε i j hpos hwit hrows
    obtain ⟨hnext, hstrip, _, hindef⟩ :=
      original_lemma42_actual_unitary_transfer (n := n) μ hμ hc X δ hX hlowδ hδ hsel a ha
        H hH S.b S.b_nondegenerate F hcompact S.Y S.W HYF S.HW
        S.W_irreducible S.HW_ne_zero S.E hform σ hσ w hw ε i j hpos hwit hrows
    exact ⟨hμ, hnext, (by cases ε <;> simpa using hstrip),
      adjacent_content_bound μ hμ, hindef⟩
  · intro M hM hrev d k hd hk hlocal e
    refine ⟨F.actualModule_reversal_pairIso_iff S.Y hrev d k hd hk e, ?_⟩
    intro hx
    let ν := contentLocalReversedRow c a d k μ
    have hbase := original_lemma42_reversed_base (n := n)
      μ hμ hc X δ hX hlowδ hδ hsel a ha
      F M hM hcompact hrev S.Y S.W S.E S.E_bijective σ hσ w hw
      d k hd hk hx hlocal e
    obtain ⟨_, θ, _, hlow, hδ', hsites, hcontents, hν⟩ := hbase
    have hpermitted := F.actualModule_permitted_reversal S.Y HYF M hM hrev d k hd hk hx e
    obtain ⟨f, _, hpositive, hwitness⟩ := hpermitted
    refine ⟨f, ⟨⟨originalContentLocalProductLeviType c a ha θ, hlow⟩,
      hδ', hsites, hcontents, hν⟩, ?_⟩
    intro ε i j hpos hwit hrows
    have he : contentLocalTwistedWeight c a ν = (d.reversed k).lowestWeight :=
      contentLocalReversedRow_twistedWeight c a d k ha μ hlocal
    have hposY : F.PositiveOnModule S.Y HYF (contentLocalTwistedWeight c a ν) := by
      simpa only [he] using hpositive.mp hpos
    have hwitY : F.DirectionalWitnessOnModule S.Y HYF (contentLocalTwistedWeight c a ν) ε i j := by
      simpa only [he] using (hwitness ε i j).mp hwit
    have hout := contentLocalReversedRow_outside_abs_level c a d k ha μ
    have hdirectional := originalUnitary_directional_witness_types (n + 1) μ hμ hc (C) a ha F hcompact
        S.Y S.W HYF S.HW S.W_irreducible S.HW_ne_zero
        twist.coaction S.E S.b.toForm hform σ hσ w hw ν hout ε i j hposY hwitY
    obtain ⟨_, _, θ₀, θ₁, _, _, ho₀, _, hh₀, hh₁, u, v, hu, hv, hs, _⟩ := hdirectional
    let τ₀ := originalContentLocalProductLeviType c a ha θ₀
    let τ₁ := originalContentLocalProductLeviType c a ha θ₁
    have hlow₀ : (C).IsLeviLowest twist τ₀ (ζ ν) := ⟨ho₀, hh₀, hlow.2.2⟩
    have hlow₀' := Eq.mp (congrArg (fun ξ : (C).Weight ↦ (C).IsLeviLowest twist τ₀ ξ)
      (originalContentTwistedWeight_selected (n + 1) μ hμ hc (C) selected rfl ν)) hlow₀
    have hh₁' := Eq.mp (congrArg (fun ξ : (C).Weight ↦ (C).IsLeviHighestWeight τ₁ ξ)
      (originalContentTwistedWeight_selected (n + 1) μ hμ hc (C) selected rfl
        (unfoldedDirectionalWeight ν ε (contentLevelIndex c a i)
          (contentNegativeLevelIndex c a j)))) hh₁
    have hp : 0 < signedContent ν (contentLevelIndex c a i) := by
      rw [hcontents, contentLevelIndex_level c a i]
      exact ha
    have hn : signedContent ν (contentNegativeLevelIndex c a j) < 0 := by
      rw [hcontents, contentNegativeLevelIndex_level c a j]
      exact neg_neg_of_pos ha
    obtain ⟨_, hnext, hstrip, _, hindef⟩ :=
      original_lemma42_compact_transfer μ hμ hc X δ hX hlowδ hδ hsel
        H hH S.b S.b_nondegenerate ν ε (contentLevelIndex c a i)
        (contentNegativeLevelIndex c a j) hp hn hrows τ₀ τ₁
        hlow₀' hh₁' ⟨u, hu⟩ ⟨v, hv⟩ hs
    exact ⟨hν, hnext, (by cases ε <;> simpa using hstrip),
      adjacent_content_bound ν hν, hindef⟩

end ClassicalFPP.SectionFour

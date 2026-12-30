import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourOriginalUnitaryTypeOccurrence
import ClassicalFPP.SectionFourActualUnitaryPredicateTransport
import ClassicalFPP.SectionFourOriginalLocalReversalTransfer

/-! The independent prescribed reversed lowest type in the same original
representation, obtained before any directional or signature assertion. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
private local instance reversedBaseRealKilling :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
private local instance reversedBaseComplexKilling :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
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

/-- A permitted reversal produces its prescribed lowest compact type
in the same original representation. The exponent condition concerns
only the reversed block; no directional witness or form is required. -/
theorem original_lemma42_reversed_base
    (F : UnitarySignatureContext (P₁) p q)
    (M : UnitaryMatrixCoordinates F) (hM : M.RealizesBlockData)
    (hcompact : ∀ η₀ hη₀, (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight
      (F.compactType η₀ hη₀) η₀)
    (hrev : F.ParallelogramReversalStatement)
    (Y : Representations.{0} (P₁)) (W : Representations.{0} (P₂))
    (E : letI := productRationalTensor Y.coaction W.coaction
      letI := corestrictRationalComodule («C» := Bfull) («D» := Bprod)
        (Φ).toBialgHom.toCoalgHom (T).coaction
      Hom ℂ (Bprod) (Y.V ⊗[ℂ] W.V) (T).V)
    (hE : Function.Bijective E)
    (σ : CompactType A₂) (hσ : σ.Occurs W.coaction)
    (w : Fin σ.dim → ℂ) (hw : OriginalNativeMatrixHighestVector (c₂) σ.action (η) w)
    (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hx : ∀ i, (d.block k).exponent i ≠ 0)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (e : F.representation d ≅ Y) :
    let ν := contentLocalReversedRow c a d k μ
    ∃ (hν : (d.reversed k).lowestWeight.IsDominantIntegral)
      (θ : CompactType (A₁ ⊗[ℝ] A₂)),
      IsRationalProductCompactType (F.compactType (d.reversed k).lowestWeight hν) σ θ ∧
      let τ := originalContentLocalProductLeviType c a ha θ
      (C).IsLeviLowest (T) τ (ζ ν) ∧
      (∃ δ' : CompactType (compactSymplecticCoordinateAlgebra (n + 1)),
        (D).IsHighestWeight δ' (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))) ∧
        (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ') ∧
      absoluteSites ν = absoluteSites μ ∧ signedContent ν = c ∧ Antitone ν := by
  intro ν
  obtain ⟨f⟩ := (F.actualModule_reversal_pairIso_iff Y hrev d k hd hk e).mpr hx
  have hdrev := unitaryDatum_reversed_isValid d k hd
  have hlowY : F.IsLowestOnModule Y (d.reversed k).lowestWeight :=
    (F.isLowestOnModule_pairIso_iff f _).mp ((hM _ hdrev).1)
  obtain ⟨hν, hoc, _⟩ := hlowY
  have hlocalrev : contentLocalTwistedWeight c a ν = (d.reversed k).lowestWeight :=
    contentLocalReversedRow_twistedWeight c a d k ha μ hlocal
  have hout := contentLocalReversedRow_outside_abs_level c a d k ha μ
  obtain ⟨θ, hθ, hoθ, hhθ⟩ := originalUnitary_type_occurrence
    (n + 1) μ hμ hc (C) a ha Y W (T).coaction E hE.1
    ν (d.reversed k).lowestWeight hlocalrev hout
    (F.compactType (d.reversed k).lowestWeight hν) (hcompact _ hν) hoc σ hσ w hw
  let τ := originalContentLocalProductLeviType c a ha θ
  have hshift := originalContentTwistedWeight_selected (n + 1) μ hμ hc (C) (Z) rfl ν
  obtain ⟨hlow, hδ', hsites, hcontents, hdominant⟩ :=
    original_lemma42_local_reversal_of_occurrence μ hμ hc X δ hX hlowδ hδ h23
      a ha d k hd hk hlocal τ hoθ (by rw [← hshift]; exact hhθ)
  refine ⟨hν, θ, hθ, ?_, hδ', hsites, hcontents, hdominant⟩
  simpa only [hshift] using hlow

end ClassicalFPP.SectionFour

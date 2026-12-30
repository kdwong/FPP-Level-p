import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourContentTransformFactors
import ClassicalFPP.SectionFourContentTransformReversalNorm
import ClassicalFPP.SectionFourOriginalHighestDominance
import ClassicalFPP.SectionFourContentTransformWitnessTypes
import ClassicalFPP.SectionFourActualUnitaryReversal
import ClassicalFPP.SectionFourOriginalNativeMatrixCoordinates

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (contentTransformParabolic n μ hμ F hmono hodd hs))
  (X : HC.{0} (splitSymplecticPresentation n).pair)
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))

local notation "s" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "Z" => I.selectedLevi h23
local notation "χ" => originalGradedCommonDeterminantCharacter n (F ∘ signedContent μ)
local notation "κ" => parabolicCharacterWeight C (χ)
local notation "T" => pairCharacterTwist χ (Z).inducing

local notation "D" => originalNativeCompactWeightData n
local notation "Bfull" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n s
local notation "ζ" => contentTransformTwistedWeight n μ hμ F hmono hodd hs C

/-- An occurring highest type with the prescribed full compact-Levi
norm is lowest in the same actual twisted selected module. -/
theorem contentTransformSelectedLevi_lowest_of_same_norm
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
    (ν : Fin n → ℤ) (τ : LeviCompactType Bfull) (ho : τ.Occurs (T).coaction)
    (hh : C.IsLeviHighestWeight τ (ζ ν))
    (hnorm : (D).weightForm (ζ ν + 2 • C.leviRhoCompact) (ζ ν + 2 • C.leviRhoCompact) =
      (D).weightForm (ζ μ + 2 • C.leviRhoCompact) (ζ μ + 2 • C.leviRhoCompact)) :
    C.IsLeviLowest (T) τ (ζ ν) := by
  have hlow := (contentTransformCommonTwist_lowest_iff n μ hμ F hmono hodd hs C (Z).inducing (Z).irreducible
    (Z).lowestType (Z).lowestWeight).mpr (Z).lowest
  let wμ : C.Weight := originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
  have hshift : wμ = (Z).lowestWeight + C.noncompactShift := hI.symm.trans (Z).weight_shift
  have hz : (Z).lowestWeight = wμ - C.noncompactShift := eq_sub_iff_add_eq.mpr hshift.symm
  have he : ζ μ = (Z).lowestWeight + κ := by
    change wμ - C.noncompactShift + κ = _
    rw [hz]
  have hb : C.IsLeviLowest (T) (characterTwistLeviType (χ).value (Z).lowestType) (ζ μ) :=
    Eq.mpr (congrArg (fun η : C.Weight ↦ C.IsLeviLowest (T)
      (characterTwistLeviType (χ).value (Z).lowestType) η) he) hlow
  exact ⟨ho, hh, fun σ η hσ hη ↦ hnorm.trans_le (hb.2.2 σ η hσ hη)⟩

/-- Every lowest compact type of the transformed common determinant twist gives a
lowest compact type of the same original ambient representation. -/
theorem contentTransformSelectedLevi_twisted_lowest_has_ambient_lowest
    (ν : Fin n → ℤ) (τ : LeviCompactType Bfull) (hlow : C.IsLeviLowest (T) τ (ζ ν)) :
    ∃ δ : CompactType (compactSymplecticCoordinateAlgebra n),
      (D).IsHighestWeight δ (originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))) ∧
      (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ := by
  let wν : C.Weight := originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))
  let η : C.Weight := wν - C.noncompactShift
  let σ := characterTwistLeviType (χ).value⁻¹ τ
  have hcancel : characterTwistLeviType (χ).value σ = τ := characterTwistLeviType_cancel (χ).value τ
  have ht : C.IsLeviLowest (T) (characterTwistLeviType (χ).value σ) (η + κ) :=
    Eq.mpr (congrArg (fun θ : LeviCompactType Bfull ↦ C.IsLeviLowest (T) θ (η + κ)) hcancel) hlow
  have hσ := (contentTransformCommonTwist_lowest_iff n μ hμ F hmono hodd hs C (Z).inducing (Z).irreducible σ η).mp ht
  obtain ⟨δ, hδ, hmin, _⟩ := (Z).lowest_correspondence σ η hσ
  have hw : η + C.noncompactShift = wν := sub_add_cancel wν C.noncompactShift
  exact ⟨δ, Eq.mp (congrArg ((D).IsHighestWeight δ) hw) hδ, hmin⟩

/-- The reversed prescribed type, whenever it occurs with its specified
highest weight, is lowest in the same twisted selected module and gives
a lowest type of the same original ambient representation. The norm
comparison is proved from the local shifted-site identity. -/
theorem contentTransformSelectedLevi_reversed_lowest_of_occurrence
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
    (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet s a).card (contentLevelIndexSet s (-a)).card)
    (k : Fin d.length) (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hlocal : contentLocalTwistedWeight s a μ = d.lowestWeight)
    (τ : LeviCompactType Bfull) (ho : τ.Occurs (T).coaction) :
    let ν := contentLocalReversedRow s a d k μ
    C.IsLeviHighestWeight τ (ζ ν) → C.IsLeviLowest (T) τ (ζ ν) ∧
      (∃ δ : CompactType (compactSymplecticCoordinateAlgebra n),
        (D).IsHighestWeight δ (originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))) ∧
        (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ) ∧ absoluteSites ν = absoluteSites μ ∧ Antitone ν := by
  intro ν hh
  have hnorm := contentTransformTwistedWeight_reversed_norm_eq n μ hμ F hmono hodd hs C a ha
    d k hd hk hlocal
  have hlow := contentTransformSelectedLevi_lowest_of_same_norm n μ hμ F hmono hodd hs C X I h23
    hI ν τ ho hh hnorm
  obtain ⟨δ, hδ, hmin⟩ := contentTransformSelectedLevi_twisted_lowest_has_ambient_lowest
    n μ hμ F hmono hodd hs C X I h23 ν τ hlow
  have hc : Antitone s := fun i j hij ↦ hmono (signedContent_antitone μ hμ hij)
  have hsites : unitaryShiftedSites (contentLocalTwistedWeight s a ν) =
      unitaryShiftedSites (contentLocalTwistedWeight s a μ) := by
    rw [contentLocalReversedRow_twistedWeight s a d k ha μ hlocal, hlocal]
    exact unitaryParallelogram_reversed_shiftedSites d k hd hk
  have habs := contentLocal_shiftedSites_eq_absoluteSites s hc a ha μ ν hsites
    (contentLocalReversedRow_outside_level s a d k μ)
  have hν : Antitone ν := by
    cases n with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ n => exact originalCompactType_highestWeight_antitone δ ν hδ
  exact ⟨hlow, ⟨δ, hδ, hmin⟩, habs, hν⟩

variable (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "r" => (contentLocalComplementSet s a).card
local notation "Axes" => contentLocalProductAxes s a ha
local notation "c₁" => s ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => s ∘ (Axes).symm ∘ Sum.inr
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)
local notation "P₁" => originalGradedLeviPair (p + q) (c₁)
local notation "Factors" => ContentTransformSelectedLeviFactors n μ hμ F hmono hodd hs C X I h23 a ha

/-- A permitted reversal on the actual chosen factor supplies the
reversed lowest type independently of every directional witness or
signature condition. Only exponents of the chosen block are restricted. -/
theorem contentTransformSelectedLevi_actual_reversed_base
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) (S : Factors)
    (U : UnitarySignatureContext (P₁) p q)
    (hγ : U.conjugation = originalGradedLeviPairConjugation (p + q) (c₁))
    (hstandard : (contentLocalNativeUnitaryMatrixCoordinates s a ha U hγ).IsStandard)
    (hrev : U.ParallelogramReversalStatement)
    (d : UnitaryBlockDatum p q) (k : Fin d.length) (hd : d.IsValid)
    (hk : (d.block k).IsParallelogram) (hlocal : contentLocalTwistedWeight s a μ = d.lowestWeight)
    (e : U.representation d ≅ S.Y) (hx : ∀ t, (d.block k).exponent t ≠ 0) :
    let ν := contentLocalReversedRow s a d k μ
    ∃ θ : CompactType (A₁ ⊗[ℝ] A₂),
      C.IsLeviLowest (T) (originalContentLocalProductLeviType s a ha θ) (ζ ν) ∧
      (∃ δ : CompactType (compactSymplecticCoordinateAlgebra n),
        (D).IsHighestWeight δ (originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))) ∧
        (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ) ∧ absoluteSites ν = absoluteSites μ ∧ Antitone ν := by
  intro ν
  obtain ⟨σ, hσ, w, hw⟩ := contentTransformSelectedLevi_prescribed_spectator
    n μ hμ F hmono hodd hs C X I h23 a ha hI S
  obtain ⟨hκ, hocc, _⟩ := actualUnitary_permitted_reversal_lowest U
    (contentLocalNativeUnitaryMatrixCoordinates s a ha U hγ) hstandard hrev S.Y d e.symm k hd hk hx
  have hτ : (contentLocalNativeUnitaryCompactCoordinates s a ha).HasHighestWeight
      (U.compactType (d.reversed k).lowestWeight hκ) (d.reversed k).lowestWeight :=
    Eq.mp (congrArg (fun K : UnitaryCompactCoordinates A₁ p q ↦ K.HasHighestWeight
      (U.compactType (d.reversed k).lowestWeight hκ) (d.reversed k).lowestWeight)
        (contentLocalNativeUnitaryMatrixCoordinates_compact s a ha U hγ))
      (hstandard.1.1 _ hκ)
  have hνlocal : contentLocalTwistedWeight s a ν = (d.reversed k).lowestWeight :=
    contentLocalReversedRow_twistedWeight s a d k ha μ hlocal
  have hout : ∀ i, |s i| ≠ a → ν i = μ i := by
    intro i hi
    apply contentLocalReversedRow_outside_level s a d k μ i
    · exact fun h ↦ hi ((congrArg abs h).trans (abs_of_pos ha))
    · exact fun h ↦ hi (by simpa only [abs_neg, abs_of_pos ha] using congrArg abs h)
  obtain ⟨θ, _, ho, hh⟩ := contentTransformUnitary_type_occurrence n μ hμ F hmono hodd hs C a ha
    S.Y S.W (T).coaction S.E S.E_bijective ν (d.reversed k).lowestWeight hνlocal hout
    (U.compactType (d.reversed k).lowestWeight hκ) hτ hocc σ hσ w hw
  exact ⟨θ, contentTransformSelectedLevi_reversed_lowest_of_occurrence n μ hμ F hmono hodd hs
    C X I h23 hI a ha d k hd hk hlocal (originalContentLocalProductLeviType s a ha θ) ho hh⟩

end ClassicalFPP.SectionFour

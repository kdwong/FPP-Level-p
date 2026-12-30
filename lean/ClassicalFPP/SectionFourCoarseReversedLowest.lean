import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCoarseFactors
import ClassicalFPP.SectionFourCoarseReversalNorm
import ClassicalFPP.SectionFourCoarseReversalContents
import ClassicalFPP.SectionFourOriginalHighestDominance

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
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

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (coarseContentParabolic n μ hμ hc))
  (X : HC.{0} (splitSymplecticPresentation n).pair)
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))

local notation "s" => signContentGrading (signedContent μ)
local notation "Q" => coarseContentParabolic n μ hμ hc
local notation "Z" => I.selectedLevi h23
local notation "χ" => coarseDeterminantCharacter n (signedContent μ)
local notation "κ" => parabolicCharacterWeight C (χ)
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
local notation "r" => (contentLocalComplementSet s 1).card
local notation "Axes" => contentLocalProductAxes s 1 zero_lt_one
local notation "c₁" => s ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => s ∘ (Axes).symm ∘ Sum.inr
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)

local notation "D" => originalNativeCompactWeightData n
local notation "Bfull" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n s
local notation "ζ" => coarseContentTwistedWeight n μ hμ hc C

/-- An occurring highest type with the prescribed full compact-Levi
norm is lowest in the same actual twisted selected module. -/
theorem coarseSelectedLevi_lowest_of_same_norm
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
    (ν : Fin n → ℤ) (τ : LeviCompactType Bfull) (ho : τ.Occurs (T).coaction)
    (hh : C.IsLeviHighestWeight τ (ζ ν))
    (hnorm : (D).weightForm (ζ ν + 2 • C.leviRhoCompact) (ζ ν + 2 • C.leviRhoCompact) =
      (D).weightForm (ζ μ + 2 • C.leviRhoCompact) (ζ μ + 2 • C.leviRhoCompact)) :
    C.IsLeviLowest (T) τ (ζ ν) := by
  have hb := coarseSelectedLevi_twisted_lowest n μ hμ hc C X I h23 hI
  exact ⟨ho, hh, fun σ η hσ hη ↦ hnorm.trans_le (hb.2.2 σ η hσ hη)⟩

/-- Every lowest compact type of the coarse determinant twist gives a
lowest compact type of the same original ambient representation. -/
theorem coarseSelectedLevi_twisted_lowest_has_ambient_lowest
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
  have hσ := (coarseContentTwist_lowest_iff n μ hμ hc C (Z).inducing (Z).irreducible σ η).mp ht
  obtain ⟨δ, hδ, hmin, _⟩ := (Z).lowest_correspondence σ η hσ
  have hw : η + C.noncompactShift = wν := sub_add_cancel wν C.noncompactShift
  exact ⟨δ, Eq.mp (congrArg ((D).IsHighestWeight δ) hw) hδ, hmin⟩

/-- The reversed prescribed type, once its actual occurrence is supplied
by the permitted unitary reversal, is lowest in the same original module.
The absolute shifted sites and their coarse signs are preserved. -/
theorem coarseSelectedLevi_reversed_lowest_of_occurrence
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
    (d : UnitaryBlockDatum (contentLevelIndexSet s 1).card (contentLevelIndexSet s (-1)).card)
    (k : Fin d.length) (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hlocal : contentLocalTwistedWeight s 1 μ = d.lowestWeight)
    (τ : LeviCompactType Bfull) (ho : τ.Occurs (T).coaction) :
    let ν := contentLocalReversedRow s 1 d k μ
    C.IsLeviHighestWeight τ (ζ ν) →
    C.IsLeviLowest (T) τ (ζ ν) ∧
    (∃ δ : CompactType (compactSymplecticCoordinateAlgebra n),
      (D).IsHighestWeight δ (originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))) ∧
      (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ) ∧
    absoluteSites ν = absoluteSites μ ∧ signContentGrading (signedContent ν) = s ∧ Antitone ν := by
  intro ν hh
  have hnorm := coarseContentTwistedWeight_reversed_norm_eq n μ hμ hc C 1 zero_lt_one
    d k hd hk hlocal
  have hlow := coarseSelectedLevi_lowest_of_same_norm n μ hμ hc C X I h23 hI ν τ ho hh hnorm
  obtain ⟨δ, hδ, hmin⟩ := coarseSelectedLevi_twisted_lowest_has_ambient_lowest
    n μ hμ hc C X I h23 ν τ hlow
  obtain ⟨habs, hsign⟩ := coarseContentReversedRow_sites_and_grading μ hμ d k hd hk hlocal
  have hν : Antitone ν := by
    cases n with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ n => exact originalCompactType_highestWeight_antitone δ ν hδ
  exact ⟨hlow, ⟨δ, hδ, hmin⟩, habs, hsign, hν⟩

end ClassicalFPP.SectionFour

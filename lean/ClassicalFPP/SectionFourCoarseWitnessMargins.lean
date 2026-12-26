import ClassicalFPP.SectionFourCoarseUnitaryNoWitness

/-! Content margins discharge the outer inequalities in witness exclusion. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates (ℂ ⊗[ℝ] A₀) g}
  {n : ℕ} (s : Fin (n + 1) → ℝ) (μ : Fin (n + 1) → ℤ)
  (hμ : Antitone μ) (hsign : signContentGrading (signedContent μ) = s)
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card

variable (F : UnitarySignatureContext P (contentLevelIndexSet s 1).card
    (contentLevelIndexSet s (-1)).card)
  (d : UnitaryBlockDatum (contentLevelIndexSet s 1).card (contentLevelIndexSet s (-1)).card)
  (B : (F.representation d).InvariantHermitianForm F.conjugation)
  (hlocal : contentLocalTwistedWeight s 1 μ = d.lowestWeight)
  (hno : UnitaryNoWitnessOnOuterRows F d B μ
    (contentLevelIndex s 1) (contentNegativeLevelIndex s 1))

include hμ hsign hlocal hno

/-- A raised directional witness is excluded once the negative content
has the stated strict margin. Local dominance is supplied by the witness. -/
theorem unitary_no_plus_witness_of_content_margin
    (i : Fin p) (j : Fin q)
    (hp : 0 < signedContent μ (contentLevelIndex s 1 i))
    (hn : signedContent μ (contentNegativeLevelIndex s 1 j) < -1) :
    ¬ F.DirectionalWitness d B .plus i j := fun (hwit : F.DirectionalWitness d B .plus i j) ↦
  hno .plus i j (coarse_plus_outer_rows_of_margin μ hμ s hsign i j hp hn
    (Eq.mpr (congrArg (fun weight : UnitaryWeight p q ↦
      (weight.shift .plus i j).IsDominantIntegral) hlocal)
      hwit.1.choose)) hwit

/-- The corresponding positive-content margin excludes the lowered
direction, including at an independently obtained reversed lowest row. -/
theorem unitary_no_minus_witness_of_content_margin
    (i : Fin p) (j : Fin q)
    (hp : 1 < signedContent μ (contentLevelIndex s 1 i))
    (hn : signedContent μ (contentNegativeLevelIndex s 1 j) < 0) :
    ¬ F.DirectionalWitness d B .minus i j := fun (hwit : F.DirectionalWitness d B .minus i j) ↦
  hno .minus i j (coarse_minus_outer_rows_of_margin μ hμ s hsign i j hp hn
    (Eq.mpr (congrArg (fun weight : UnitaryWeight p q ↦
      (weight.shift .minus i j).IsDominantIntegral) hlocal)
      hwit.1.choose)) hwit

#check unitary_no_plus_witness_of_content_margin
#print axioms unitary_no_plus_witness_of_content_margin
#check unitary_no_minus_witness_of_content_margin
#print axioms unitary_no_minus_witness_of_content_margin

end ClassicalFPP.SectionFour

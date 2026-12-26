import ClassicalFPP.SectionFiveQuaternionicHighestWeightUnique
import ClassicalFPP.SectionFiveHighestDominance

/-! Dominant integral rows of arbitrary original quaternionic compact types. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every highest weight of an original positive-rank compact factor is a
dominant row of nonnegative integers. -/
theorem originalCompactType_highest_dominant_row
    (n : ℕ) (τ : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (χ : Module.Dual ℂ (minusculeCartan (I := Fin (n + 1))))
    (hχ : OriginalCompactTypeHighest n τ χ) :
    ∃ μ : Weight (n + 1), Antitone μ ∧ χ = minusculeRowWeight (fun i ↦ (μ i : ℂ)) := by
  letI := τ.action
  let d := (lieAction (Fin τ.dim → ℂ)).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieModule.compLieHom _ d
  obtain ⟨v, hv⟩ := hχ
  obtain ⟨b, e, H, hcoord, hbase, _, hpositive⟩ := exists_minusculePositiveAlgebra n
  have hv' : IsHighestWeightVector (minusculeCartan (I := Fin (n + 1)))
      (positiveRootSubalgebra (minusculeCartan (I := Fin (n + 1))) H) χ v :=
    hpositive ▸ hv
  exact highest_weight_is_dominant_row b e hcoord H
    (fun i ↦ (hbase i.val).mp (b.isPos_of_mem_support i.property)) χ v hv'

end ClassicalFPP.SectionFive

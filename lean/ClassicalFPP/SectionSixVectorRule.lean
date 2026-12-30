import ClassicalFPP.SectionSixVectorWeights
import ClassicalFPP.SectionSixRowDirection
import ClassicalFPP.SectionSixRealWeightCoordinates
import ClassicalFPP.CompactHighestCoroot

/-! The compact vector tensor rule and dominance in the original orthogonal rows. -/

noncomputable section
open LieAlgebra Module Langlands.RealCoveringGroups
open ClassicalFPP.SectionFive (minusculeShift)
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing
open private ClassicalFPP.CompactWeightData.compactLieInclusion from ClassicalFPP.RationalFirstLevel

variable {a b ε δ : ℕ}

theorem RaiseFree.vector {α : Weight a} {i : Fin a} (h : RaiseFree α i) (ha : Antitone α) :
    VectorNeighbor ε α (minusculeShift α (.inl i)) :=
  .inl ⟨⟨_, rfl⟩, dominantRow_of_nonneg (h.admissible ha).1 (h.admissible ha).2⟩

theorem LowerFree.vector {α : Weight a} {i : Fin a} (h : LowerFree α i) (ha : Antitone α) :
    VectorNeighbor ε α (minusculeShift α (.inr i)) :=
  .inl ⟨⟨_, rfl⟩, dominantRow_of_nonneg (h.admissible ha).1 (h.admissible ha).2⟩

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)

theorem compactDominant_of_real_highest {τ : CompactType A} {μ : Dual ℂ D.h}
    (hr : C.IsRealWeight μ) (hw : D.IsHighestWeight τ μ) : C.compactDominant μ := by
  let _ := τ.action
  let f := (RationalComodule.lieAction (B := ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ)).comp
    (ClassicalFPP.CompactWeightData.compactLieInclusion P)
  obtain ⟨v, hv, hg, hp⟩ := hw
  exact ⟨hr, C.compactHighest_coroot_nonneg f μ hv hg hp⟩

end ClassicalFPP.SectionSix

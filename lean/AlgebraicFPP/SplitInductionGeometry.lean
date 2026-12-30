import AlgebraicFPP.OrdinarySplitInduction

/-! Compact reciprocity hypotheses for a real split grading. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule SectionSix ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

variable (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H)

variable (hp : complexificationLieEquiv P.theta H = -H)
  [P.pairCoordinates.Presentation] [(splitLevi P H).Presentation]
local notation "N" => splitInduction P H K hP hr hp

theorem split_induction_sum :
    (N).parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤ := by
  rw [parabolic]
  exact compact_sum P H hr hp

theorem split_induction_tangent (X : (N).parabolicData.parabolic) (hx : X.val ∈ P.k) :
    X ∈ (N).parabolicData.parabolicPair.inclusion.range := by
  have hm : X.val ∈ nonnegativeAdjointSubalgebra H := by
    rw [← parabolic P H K hP hr hp]
    exact X.property
  have hzero : ⁅H,X.val⁆ = 0 := (compact_mem_iff P H hp hx).mp hm
  obtain ⟨D,hD⟩ := compact_inclusion P H K hP hr hp ⟨X.val,hx⟩ hzero
  exact ⟨D,Subtype.ext hD⟩

theorem split_projection_onto : Function.Surjective (N).parabolicData.projection := by
  intro Y
  exact ⟨⟨Y.val,adjointCentralizer_le_nonnegative H Y.property⟩,
    projection_fixed P H K hP hr hp Y⟩

end ClassicalFPP.OrdinaryGrading

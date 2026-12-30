import AlgebraicFPP.OrdinaryStabilizer
import AlgebraicFPP.OrdinarySplitGrading
import ClassicalFPP.OrdinaryGradingNormalization
import ClassicalFPP.OrdinaryPositiveRadical

/-! Normalized induction from the Levi of a real split grading. -/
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
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A
local notation "θ" => complexificationLieEquiv P.theta

local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u" => rationalStabilizerRestriction P.adjoint H
local notation "O" => compactPair P (u)
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

/-- The zero eigenspace with the adjoint action of the full compact
stabilizer, including the inverse image in a covering group. -/
abbrev splitLevi : GKCoordinates (B) (Z) :=
  leviPair P (u) H (stabilizer_separates P H) (stabilizer_fixes P H)

local notation "hs" => stabilizer_separates P H
local notation "hf" => stabilizer_fixes P H
local notation "M" => splitLevi P H
local notation "q" => nonnegativeAdjointSubalgebra H

variable (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H)

@[instance_reducible] def splitLeviPresentation : (M).Presentation :=
  leviPresentation P (u) H (hs) (hf) (stabilizerPresentation P H K hP hr)


variable (hp : complexificationLieEquiv P.theta H = -H)
  [P.pairCoordinates.Presentation] [(splitLevi P H).Presentation]
local notation "hA" => eigenspaces_span P H hr hp
local notation "hR" => eigenvalues_real P H hr hp

/-- The normalization is the half-trace of the action on the positive
adjoint eigenspaces. -/
def splitInduction : OrdinaryInduction.NormalizedData P.pairCoordinates (M) := by
  letI := stabilizerPresentation P H K hP hr
  exact normalized P (u) H (hs) (hf) (hA) (hR) hr

local notation "N" => splitInduction P H K hP hr hp

theorem parabolic : (N).parabolicData.parabolic = (q) := rfl

theorem compact_coordinate :
    (N).parabolicData.compact.coordinate = (u) := rfl

theorem compact_inclusion (Y : P.k) (hy : ⁅H,Y.val⁆ = 0) :
    Y.val ∈ (N).parabolicData.ambientPair.inclusion.range :=
  stabilizer_tangent P H Y hy

theorem point_stabilizes (p : (B) →ₐ[ℂ] ℂ) :
    atPoint (p.comp (N).parabolicData.compact.coordinate.toAlgHom) P.adjoint H = H :=
  stabilizer_point P H p

theorem positive_radical :
    LinearMap.range (N).parabolicData.radicalEmbedding = positiveAdjointSpace H := by
  letI := stabilizerPresentation P H K hP hr
  exact (radical_range P (u) H (hs) (hf) (hA) (hR)).trans
    (adjointGradingRadical_eq_positiveAdjointSpace H (hA) (hR))

theorem projection_eq (Y : q) :
    (N).parabolicData.projection Y = adjointGradingLeviProjection H (hA) (hR) Y := rfl

theorem projection_fixed (Y : Z) :
    (N).parabolicData.projection ⟨Y.val,adjointCentralizer_le_nonnegative H Y.property⟩ = Y :=
  adjointGradingLeviProjection_left H (hA) (hR) Y

theorem projection_difference (Y : (N).parabolicData.parabolic) :
    Y.val - ((N).parabolicData.projection Y).val ∈ positiveAdjointSpace H := by
  let V : Z := (N).parabolicData.projection Y
  let W : (N).parabolicData.parabolic :=
    ⟨V.val,adjointCentralizer_le_nonnegative H V.property⟩
  rw [← positive_radical P H K hP hr hp,(N).parabolicData.radical_range]
  refine ⟨Y-W,?_,rfl⟩
  change (N).parabolicData.projection (Y-W) = 0
  rw [map_sub,show (N).parabolicData.projection W = V from
    projection_fixed P H K hP hr hp V,sub_self]

end ClassicalFPP.OrdinaryGrading

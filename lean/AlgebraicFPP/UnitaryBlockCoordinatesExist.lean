import AlgebraicFPP.UnitaryBlockEntryGeometry
import AlgebraicFPP.UnitaryBlockPairPresentations
import AlgebraicFPP.UnitarySplitBorelEntries
import AlgebraicFPP.PositiveGradingActions

/-! The algebraic pairs and grading projections required for unitary block induction. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "M" => UnitaryMatrixLie p q
local notation "A₁" => (ℂ ⊗[ℝ] A)

open ABPTV BlockInductionCoordinates
namespace BlockRestrictions
variable {s : d.StandardSplitBasis} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (W : C.BlockRestrictions d s.matrix B D)
variable [FiniteDimensional ℂ g]
local notation "H" => blockElement C d
local notation "L" => OrdinaryInduction.SRV.elementCentralizer (H)
local notation "U" => nonnegativeAdjointSubalgebra (H)
local notation "N" => adjointGradingRadical (H)
open ReductiveGrading
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "K" => splitElement C s
local notation "T" => (L) ⊓ nonnegativeAdjointSubalgebra (K)
local notation "O" => compactPullback P W.restriction
local notation "O₁" => compactPullback (O) W.cartanRestriction
local notation "S" => W.ambientPresentation
local notation "S₁" => W.splitAmbientPresentation
local notation "P₀" => parabolicPair (O) (S) (H) W.block_fixed
local notation "L₀" => leviPair (O) (S) (H) W.block_fixed
local notation "L₁" => compactPullback (L₀) W.cartanRestriction
local notation "J" => intersectionPair (O₁) (S₁) (H) (K) W.block_fixed_split W.split_fixed

local notation "hA" => block_span (C := C) (d := d)
local notation "hr" => block_real (C := C) (d := d)

/-- The two compact restrictions and the two matrix gradings give the
ordinary and cohomological induction coordinates of the block datum. -/
def coordinates : C.BlockInductionCoordinates d B D where
  order := s.order
  splitBasis := s.matrix
  orthonormal := s.orthonormal
  hermitian := s.hermitian
  support := s.support
  parabolic := U
  levi := L
  radical := N
  borel := T
  parabolic_entries := BlockRestrictions.parabolic_entries
  levi_entries := BlockRestrictions.levi_entries
  radical_entries := BlockRestrictions.radical_entries
  borel_entries := BlockRestrictions.borel_entries (s := s)
  levi_le := adjointCentralizer_le_nonnegative (H)
  borel_le := inf_le_left
  projection := adjointGradingLeviProjection (H) (hA) (hr)
  projection_entries := BlockRestrictions.projection_entries
  restriction := W.restriction
  restriction_surjective := W.restriction_surjective
  restriction_kernel := W.restriction_kernel
  cartanRestriction := W.cartanRestriction
  cartanRestriction_surjective := W.cartanRestriction_surjective
  cartanRestriction_kernel := W.cartanRestriction_kernel
  ambientPair := O
  parabolicPair := P₀
  leviPair := L₀
  splitLeviPair := L₁
  borelPair := J
  ambientPairPresentation := S
  parabolicPairPresentation := parabolicPresentation (O) (S) (H) W.block_fixed
  leviPairPresentation := leviPresentation (O) (S) (H) W.block_fixed
  splitLeviPairPresentation := W.splitLeviPresentation
  borelPairPresentation :=
    intersectionPresentation (O₁) (S₁) (H) (K) W.block_fixed_split W.split_fixed
  ambient_restriction := compactPullback_restriction P W.restriction
  parabolic_inclusion := ⟨rfl,parabolic_adjoint (O) (S) (H) W.block_fixed⟩
  levi_inclusion := W.into_ambient
  split_restriction := compactPullback_restriction (L₀) W.cartanRestriction
  borel_inclusion := W.borel_inclusion
  radical_finite := inferInstance
  radicalCoaction := positiveCoaction (H) (hA) (hr) (O) (S) W.block_fixed
  radical_adjoint := positiveCoaction_adjoint (H) (hA) (hr) (O) (S) W.block_fixed
  radicalAction := positiveAction (H) (hA) (hr)
  radical_bracket := positiveAction_apply (H) (hA) (hr)

end BlockRestrictions

end UnitaryMatrixCoordinates

end ClassicalFPP

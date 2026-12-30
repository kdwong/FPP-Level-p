import AlgebraicFPP.UnitaryCompactSplitGrading
import AlgebraicFPP.UnitaryPairRestrictions
import AlgebraicFPP.GradedIntersection

/-! The restricted pairs of the ambient algebra, the Levi, and its Borel subalgebra. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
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

def ambientPresentation : (O).Presentation :=
  compactPullbackPresentation P W.restriction R W.restriction_surjective
    W.block_points W.block_reductive

def splitAmbientPresentation : (O₁).Presentation := by
  letI : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.of_surjective W.restriction.toAlgHom W.restriction_surjective
  exact compactPullbackPresentation (O) W.cartanRestriction W.ambientPresentation
    W.cartanRestriction_surjective W.split_points W.split_reductive

local notation "S" => W.ambientPresentation
local notation "S₁" => W.splitAmbientPresentation
local notation "P₀" => parabolicPair (O) (S) (H) W.block_fixed
local notation "L₀" => leviPair (O) (S) (H) W.block_fixed
local notation "L₁" => compactPullback (L₀) W.cartanRestriction
local notation "J" => intersectionPair (O₁) (S₁) (H) (K) W.block_fixed_split W.split_fixed

def splitLeviPresentation : (L₁).Presentation := by
  letI : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.of_surjective W.restriction.toAlgHom W.restriction_surjective
  exact compactPullbackPresentation (L₀) W.cartanRestriction
    (leviPresentation (O) (S) (H) W.block_fixed)
    W.cartanRestriction_surjective W.split_points W.split_reductive

theorem into_ambient :
    PairLieInclusion (L₀) (O) (L).incl :=
  ⟨rfl,levi_adjoint (O) (S) (H) W.block_fixed⟩

theorem into_split_ambient :
    PairLieInclusion (J) (O₁) (T).incl :=
  ⟨rfl,intersection_adjoint (O₁) (S₁) (H) (K) W.block_fixed_split W.split_fixed⟩

theorem borel_inclusion : PairLieInclusion (J) (L₁)
    (LieSubalgebra.inclusion (show (T) ≤ (L) from inf_le_left)) :=
  (W.into_ambient.pull W.cartanRestriction).through W.into_split_ambient
    (fun _ _ h ↦ Subtype.ext h) _ rfl

end BlockRestrictions

end UnitaryMatrixCoordinates

end ClassicalFPP

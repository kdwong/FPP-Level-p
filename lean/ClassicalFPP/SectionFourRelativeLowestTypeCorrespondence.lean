import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourNormalizedStagesInput

noncomputable section
open Langlands.HarishChandra
open LieAlgebra CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

universe u
attribute [local instance] LieRing.ofAssociativeRing

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation] {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]

/-- A lowest-type parameter belongs to the parameter set precisely when
it is attained by an actual rational compact highest weight. This is
the condition that the label lie in `Λa` in SRV, Definition 2.5. -/
def IsLeviPacketParameter {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
    {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q) (α : C.Weight) : Prop :=
  ∃ (τ : LeviCompactType B) (ξ : C.Weight), C.IsLeviHighestWeight τ ξ ∧ C.IsLeviLambdaA ξ α

/-- An occurring compact type whose highest weight has the specified
Levi lowest-type parameter, in the sense of SRV, Definition 2.5. -/
def HasLeviPacketType {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
    {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
    (α : C.Weight) (Z : Representations.{u} Q.leviPair) : Prop :=
  ∃ (τ : LeviCompactType B) (ξ : C.Weight), τ.Occurs Z.coaction ∧
    C.IsLeviHighestWeight τ ξ ∧ C.IsLeviLambdaA ξ α

/-- The admissible packet consists of irreducible Harish--Chandra modules
having a lowest compact type with the prescribed Levi parameter. -/
def InLeviAdmissiblePacket {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
    {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
    (α : C.Weight) (Z : Representations.{u} Q.leviPair) : Prop :=
  Z.IsHarishChandra ∧ Z.IsIrreducible ∧
    ∃ (τ : LeviCompactType B) (ξ : C.Weight), C.IsLeviLowest Z τ ξ ∧ C.IsLeviLambdaA ξ α

/-- Half the actual adjoint trace on the relative nilradical, restricted
to the original compact Cartan through its actual tangent inclusion. -/
def relativeCartanRho (N : NestedNormalizedParabolicData Q₁ Q₂)
    (C₁ : BottomLayerCartan D Q₁) : C₁.Weight :=
  letI := N.relative.radical_finite
  (1 / 2 : ℂ) • (LinearMap.trace ℂ N.relative.radical.V).comp
    (N.relative.radical.action.toLinearMap.comp
      (N.relative.parabolicPair.inclusion.toLinearMap.comp C₁.tangent))

/-- Inside the outer Levi, the actual inner parabolic is the parabolic
defined by the outer lowest-type parameter. This is a root-space
condition on the genuine inclusions, with no representation-theoretic
constituent or spectral assertion. -/
def IsRelativeLambdaAParabolic (N : NestedNormalizedParabolicData Q₁ Q₂)
    (C₂ : BottomLayerCartan D Q₂) (α : C₂.Weight) : Prop :=
  ∀ β : Q₂.C.h.root, (β.1 Q₂.grading).re = 0 →
    (0 ≤ D.weightForm α (C₂.root β) ↔
      (rootSpace Q₂.C.h (β.1 : Q₂.C.h → ℂ)).toSubmodule ≤ Q₁.q.toSubmodule)

/-- The selected relation uses the actual normalized relative induction.
Its compact-type condition concerns the whole occurring compact type,
with the prescribed highest weight and Levi parameter. -/
def RelativePacketSubquotient (N : NestedNormalizedParabolicData Q₁ Q₂)
    (C₂ : BottomLayerCartan D Q₂) (α : C₂.Weight)
    (Z : Representations.{u} Q₁.leviPair) (Y : Representations.{u} Q₂.leviPair) : Prop :=
  Representations.IsSubquotient Y
    ((N.relative.rightInductionFunctor Q₂.levi_preservesBracket N.relative.degree).obj Z) ∧
      HasLeviPacketType C₂ α Y

/-- The corresponding Levi module belongs to the packet specified by the shifted parameter. -/
theorem correspondingLeviDatum_mem_packet
    {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
    {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q}
    {X : HC.{u} ρP.pair} {μ lambdaA : C.Weight} (Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA) :
    InLeviAdmissiblePacket C (lambdaA - Q.rhoU.comp C.includeCompact) Z.inducing :=
  ⟨Z.harishChandra, Z.irreducible, Z.lowestType, Z.lowestWeight, Z.lowest, Z.levi_lambda⟩

end ClassicalFPP.SectionFour

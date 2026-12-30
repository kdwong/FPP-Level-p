import AlgebraicFPP.OrthogonalCutSummands
import AlgebraicFPP.CompactBlockTangent
import AlgebraicFPP.GeneratedLeviCover
import AlgebraicFPP.CompactStabilizerTangent
import ClassicalFPP.GoodRangeUnitaryReflection

/-! The compact Lie algebra of a paired grading and its two factors. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  {φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)}
  {s : Set J}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g

/-- Directions of the compact subgroup carried by the indicated summand. -/
abbrev summandTangents (Q : ProperThetaStableParabolic P F)
    (φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
    (s : Set J) : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
  (directions φ s Q.grading.val P.pairCoordinates : Set (𝔨))

open ABPTV
namespace OrthogonalCut
local notation "U₁" => summandTangents Q φ s
local notation "U₂" => summandTangents Q φ sᶜ
local notation "L₁" => block φ s (H)
local notation "L₂" => block φ sᶜ (H)
local notation "A₁" => coordinate (U₁)
local notation "A₂" => coordinate (U₂)

variable (C : OrthogonalCut Q φ s)
  [P.pairCoordinates.Presentation] (K : CompactRealization A)
  (hP : P.AdjointDefinedOverReal)
  (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)

include C K hP hk in
theorem tangent_iff (D : 𝔨) :
    (∃ E, coordinateTangentMap (restrict (U₁)) E = D) ↔ D ∈ (U₁) := by
  letI : FiniteDimensional ℂ (𝔨) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  have h := tangent_range_block φ s (H) P.pairCoordinates C.involutive C.card
    C.opposite K.algebraicPoints K.linearlyReductive hk (P.pairCoordinatesConjugation hP)
    rfl C.real_block
  change D ∈ (coordinateTangentMap (restrict (U₁))).range ↔ _
  rw [h]
  rfl

theorem levi_map (Q : ProperThetaStableParabolic P F)
    (φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
    (s : Set J) : Nonempty (LeviMap Q.restriction (summandTangents Q φ s)) := by
  refine LeviMap.exists_of_fixed Q.restriction_surjective P.adjoint Q.grading.val
    Q.restriction_kernel ?_
  intro D hD
  letI := P.adjoint
  change TauCeti.Comodule.coactComponent (tangentFunctional (B) D) Q.grading.val = 0
  rw [P.adjoint_differential]
  exact hD.2

include C K hP hk in
theorem splits : Splits Q.restriction (U₁) (U₂) := by
  refine ⟨C.tangent_iff K hP hk,C.complement.tangent_iff K hP hk,?_,?_,?_⟩
  · intro D hD E hE
    apply P.injective_inclusion
    rw [P.inclusion.map_lie,map_zero]
    exact block_commute φ s (H) disjoint_compl_right hD hE
  · intro D hD hE
    apply P.injective_inclusion
    rw [map_zero]
    exact block_disjoint φ s (H) hD hE
  intro D
  have hi : coordinateTangentMap Q.restriction D = Q.compactInclusion D :=
    tangentFunctional_injective
      ((coordinateTangentMap_functional _ _).trans (Q.compact_differential D).symm)
  rw [hi]
  exact C.split_tangent _ ((compact_stabilizer_tangent Q _).mp ⟨D,rfl⟩)

end OrthogonalCut

end ClassicalFPP.CompactFactor

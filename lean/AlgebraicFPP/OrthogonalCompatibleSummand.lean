import AlgebraicFPP.OrthogonalFixedTensor
import AlgebraicFPP.OrthogonalSummand

/-! A tensor decomposition with the compact inclusion and the real
structure on the complementary summand fixed by the ambient pair. -/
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
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] (Q : ProperThetaStableParabolic P F)
  (φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
  (s : Set J)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g

open ABPTV
local notation "U₁" => summandTangents Q φ s
local notation "U₂" => summandTangents Q φ sᶜ
local notation "L₁" => block φ s (H)
local notation "L₂" => block φ sᶜ (H)
local notation "A₁" => coordinate (U₁)
local notation "A₂" => coordinate (U₂)


open SectionFour SectionSeven Langlands.HarishChandra CategoryTheory
variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]


variable {Q φ s} {hP : P.AdjointDefinedOverReal} {Z : Representations.{0} Q.leviPair}
open OrthogonalCut

def OrthogonalSummand.CompatibleComplement (T : OrthogonalSummand Q φ s hP Z) : Prop :=
  (∀ t, (T.second.inclusion t).val = P.inclusion (coordinateTangentMap (restrict (U₂)) t)) ∧
  T.secondReal.coordinate = CoordinateConjugation.complexification (A₂) ∧
  (∀ x, (T.secondReal.lie x).val = σ x.val)

theorem OrthogonalCut.compatible_summand [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (C : OrthogonalCut Q φ s) (K : CompactRealization A)
    (hP : P.AdjointDefinedOverReal) (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (Z : Representations.{0} Q.leviPair) (hz : Z.IsIrreducible) (hZ : Z.IsHarishChandra) :
    ∃ T : OrthogonalSummand Q φ s hP Z, T.CompatibleComplement := by
  obtain ⟨M,R₁,γ₁,ht,hγ,hσ⟩ := C.factor K hP hk
  obtain ⟨N,R₂,γ₂,hu,hδ,hτ⟩ := C.complement.factor K hP hk
  letI := R₁
  letI := R₂
  obtain ⟨Y,W,L,hY,hw,hW,hl⟩ :=
    C.tensor_on_factors K hP hk M γ₁ N γ₂ ht hγ hσ hu hδ hτ Z hz hZ
  let T : OrthogonalSummand Q φ s hP Z := {
    first := M
    firstPresentation := R₁
    firstReal := γ₁
    firstCompact := real_family (compact K (U₁)) γ₁ hγ
    second := N
    secondPresentation := R₂
    secondReal := γ₂
    secondCompact := real_family (compact K (U₂)) γ₂ hδ
    Y := Y
    W := W
    cover := L
    simple := hY
    irreducible := hw
    harishChandra := hW
    sum := hl
    inclusion := ht
    coordinate_real := hγ
    conjugation := hσ }
  exact ⟨T,hu,hδ,hτ⟩

end ClassicalFPP.CompactFactor

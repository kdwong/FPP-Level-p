import AlgebraicFPP.OrthogonalTensorFactors
import AlgebraicFPP.HCObject

/-! The two connected compact factors and the selected tensor
constituents of a real grading centralizer. -/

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

/-- The decomposition of a specified Levi module on the covering product.
The first simple factor is a Harish-Chandra object. The second is given
by its action, with irreducibility and the Harish-Chandra property. -/
structure OrthogonalSummand (hP : P.AdjointDefinedOverReal)
    (Z : Representations.{0} Q.leviPair) where
  first : GKCoordinates (ℂ ⊗[ℝ] A₁) (L₁)
  [firstPresentation : first.Presentation]
  firstReal : PairConjugation first
  firstCompact : SectionFive.CompactRealization firstReal
  second : GKCoordinates (ℂ ⊗[ℝ] A₂) (L₂)
  [secondPresentation : second.Presentation]
  secondReal : PairConjugation second
  secondCompact : SectionFive.CompactRealization secondReal
  Y : HC.{0} firstPresentation.pair
  W : Representations.{0} second
  cover : LeviCover (Q.leviPairConjugation hP) firstReal secondReal Z
    (inCoordinates firstPresentation Y) W
  simple : Simple Y
  irreducible : W.IsIrreducible
  harishChandra : W.IsHarishChandra
  sum : ∀ (x : L₁) (y : L₂), (cover.map.lie (x,y)).val = x.val + y.val
  inclusion : ∀ D, (first.inclusion D).val =
    P.inclusion (coordinateTangentMap (restrict (U₁)) D)
  coordinate_real : firstReal.coordinate = CoordinateConjugation.complexification (A₁)
  conjugation : ∀ X, (firstReal.lie X).val = σ X.val

attribute [instance] OrthogonalSummand.firstPresentation OrthogonalSummand.secondPresentation

variable {Q φ s}
theorem OrthogonalCut.summand [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (C : OrthogonalCut Q φ s) (K : CompactRealization A)
    (hP : P.AdjointDefinedOverReal) (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (Z : Representations.{0} Q.leviPair) (hz : Z.IsIrreducible) (hZ : Z.IsHarishChandra) :
    Nonempty (OrthogonalSummand Q φ s hP Z) := by
  obtain ⟨M,R₁,γ₁,k₁,N,R₂,γ₂,k₂,Y,W,L,hY,hw,hW,hl,ht,hγ,hσ,_⟩ :=
    C.tensor_decomposition K hP hk Z hz hZ
  exact ⟨{
    first := M
    firstPresentation := R₁
    firstReal := γ₁
    firstCompact := k₁
    second := N
    secondPresentation := R₂
    secondReal := γ₂
    secondCompact := k₂
    Y := Y
    W := W
    cover := L
    simple := hY
    irreducible := hw
    harishChandra := hW
    sum := hl
    inclusion := ht
    coordinate_real := hγ
    conjugation := hσ }⟩

end ClassicalFPP.CompactFactor

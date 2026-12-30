import AlgebraicFPP.OrthogonalCutCover
import AlgebraicFPP.CoveredTensorFactors

/-! Tensor factors on the paired summands of a grading centralizer. -/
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

open SectionFour SectionSeven Langlands.HarishChandra CategoryTheory
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Q.ambientPair.Presentation]


include C K hk in
/-- On the covering product the given simple Levi module is a simple
tensor product. Both actions use the actual connected subgroups. -/
theorem tensor_decomposition
    (Z : Representations.{0} Q.leviPair) (hz : Z.IsIrreducible) (hZ : Z.IsHarishChandra) :
    ∃ (M : GKCoordinates (ℂ ⊗[ℝ] A₁) (L₁)) (R : M.Presentation) (γ₁ : PairConjugation M)
      (_ : SectionFive.CompactRealization γ₁)
      (N : GKCoordinates (ℂ ⊗[ℝ] A₂) (L₂)) (_ : N.Presentation) (γ₂ : PairConjugation N)
      (_ : SectionFive.CompactRealization γ₂)
      (Y : HC.{0} R.pair) (W : Representations.{0} N)
      (T : LeviCover (Q.leviPairConjugation hP) γ₁ γ₂ Z (ABPTV.inCoordinates R Y) W),
      Simple Y ∧ W.IsIrreducible ∧ W.IsHarishChandra ∧
      (∀ x y, (T.map.lie (x,y)).val = x.val + y.val) ∧
      (∀ D, (M.inclusion D).val = P.inclusion (coordinateTangentMap (restrict (U₁)) D)) ∧
      γ₁.coordinate = CoordinateConjugation.complexification (A₁) ∧
      (∀ X, (γ₁.lie X).val = σ X.val) ∧ Function.Injective N.inclusion := by
  obtain ⟨M,R,γ₁,hi,hγ,hσ⟩ := C.factor K hP hk
  letI := R
  obtain ⟨N,R₂,γ₂,real₂,γ,T,ht,h₂,hj⟩ :=
    C.cover K hP hk γ₁ (LieEquiv.refl : L₁ ≃ₗ⁅ℂ⁆ L₁) hγ hσ hi
  letI := R₂
  obtain ⟨Y,W,L,hY,hw,hW,hL,_⟩ := T.tensor_factors ht Z hz hZ
  refine ⟨M,R,γ₁,real_family (compact K (U₁)) γ₁ hγ,
    N,R₂,γ₂,real₂,Y,W,L,hY,hw,hW,?_,hi,hγ,hσ,h₂⟩
  rw [hL]
  exact hj

end OrthogonalCut

end ClassicalFPP.CompactFactor

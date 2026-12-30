import AlgebraicFPP.OrthogonalTensorFactors

/-! A simultaneous choice of the complementary factor in Levi tensor decompositions. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace CompactFactor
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
/-- Tensor decomposition with both compact pairs prescribed. This
permits the same second factor to be used at two nested parabolics. -/
theorem tensor_on_factors
    (M : GKCoordinates (ℂ ⊗[ℝ] A₁) (L₁)) [R₁ : M.Presentation] (γ₁ : PairConjugation M)
    (N : GKCoordinates (ℂ ⊗[ℝ] A₂) (L₂)) [R₂ : N.Presentation] (γ₂ : PairConjugation N)
    (ht : ∀ D, (M.inclusion D).val = P.inclusion (coordinateTangentMap (restrict (U₁)) D))
    (hγ : γ₁.coordinate = CoordinateConjugation.complexification (A₁))
    (hr : ∀ x, (γ₁.lie x).val = σ x.val)
    (hi₂ : ∀ D, (N.inclusion D).val = P.inclusion (coordinateTangentMap (restrict (U₂)) D))
    (hγ₂ : γ₂.coordinate = CoordinateConjugation.complexification (A₂))
    (hσ₂ : ∀ x, (γ₂.lie x).val = σ x.val)
    (Z : Representations.{0} Q.leviPair) (hz : Z.IsIrreducible) (hZ : Z.IsHarishChandra) :
    ∃ (Y : HC.{0} R₁.pair) (W : Representations.{0} N)
      (L : LeviCover (Q.leviPairConjugation hP) γ₁ γ₂ Z (ABPTV.inCoordinates R₁ Y) W),
      Simple Y ∧ W.IsIrreducible ∧ W.IsHarishChandra ∧
        ∀ x y, (L.map.lie (x,y)).val = x.val + y.val := by
  letI : Algebra.FiniteType ℂ F := finiteType_levi Q
  obtain ⟨a⟩ := levi_map Q φ s
  obtain ⟨b⟩ := levi_map Q φ sᶜ
  let e := (LieEquiv.refl : (L₁) ≃ₗ⁅ℂ⁆ (L₁))
  let j := LieEquiv.ofBijective (join φ s (H) Q.l (mem_levi Q) e)
    (join_bijective φ s (H) Q.l (mem_levi Q) e C.involutive C.opposite
      C.eigenvalue C.diagonal C.separate)
  have hj (x : L₁) (y : L₂) : (j (x,y)).val = x.val + y.val := rfl
  have he (x : L₁) (y : L₂) : j (γ₁.lie x,γ₂.lie y) =
      (Q.leviPairConjugation hP).lie (j (x,y)) := by
    apply Subtype.ext
    change (j (γ₁.lie x,γ₂.lie y)).val = σ (j (x,y)).val
    rw [hj,hj,hr,hσ₂,map_add]
  have hi (D E) : j (M.inclusion D,N.inclusion E) =
      Q.leviPair.inclusion (coordinateTangentMap a.hom D) +
        Q.leviPair.inclusion (coordinateTangentMap b.hom E) := by
    apply Subtype.ext
    change (j _).val = (Q.leviPair.inclusion (coordinateTangentMap a.hom D)).val +
      (Q.leviPair.inclusion (coordinateTangentMap b.hom E)).val
    rw [hj,ht,hi₂,levi_factor_inclusion a,levi_factor_inclusion b]
  obtain ⟨γ,T,hc,hj'⟩ := (C.splits K hP hk).pair_cover K a b Q.restriction_surjective
    (Q.compactLevi_connected hk) (Q.leviPairConjugation hP) γ₁ γ₂ hγ hγ₂
    (Q.compactLeviCoordinateConjugation_apply hP) j he hi
  obtain ⟨Y,W,L,hY,hw,hW,hL,_⟩ := T.tensor_factors hc Z hz hZ
  refine ⟨Y,W,L,hY,hw,hW,?_⟩
  rw [hL,hj']
  exact hj

end OrthogonalCut
end CompactFactor

end ClassicalFPP

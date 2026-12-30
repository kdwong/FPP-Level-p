import AlgebraicFPP.Symplectic.ExteriorRelative
import ClassicalFPP.ParabolicDeterminantTwist

/-! Identification of the two nilradicals from the parabolic projection. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open SectionTen
open RationalComodule Representations RationalCoinduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I g h C D₀ n l : Type}
  [CommRing C] [HopfAlgebra ℂ C] [CommRing D₀] [HopfAlgebra ℂ D₀]
  [LieRing n] [LieAlgebra ℂ n] [LieRing l] [LieAlgebra ℂ l]
  [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing I] [HopfAlgebra ℝ I]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℂ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation] 
  {X : GKCoordinates C n} [X.Presentation] {L : GKCoordinates D₀ l} [L.Presentation]
  {N : RelativeNormalizedInductionData X L}
  {S : GKCoordinates (ℂ ⊗[ℝ] B) h} [D : S.Presentation]
  {Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)} [Q.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "R" => productPairCoordinates P.pairCoordinates S
local notation "T" => productPairCoordinates Q.ambientPair S
local notation "r" => productPairCoordinates_restrictFirst P.pairCoordinates S Q.compactPairRestriction
local notation "p₂" => (⊤ : LieSubalgebra ℂ h)
local notation "pq" => LieHom.range (Q.q.incl.prodMap (LieSubalgebra.incl (p₂)))
local notation "Tp" => productParabolicPair Q.q (p₂) Q.parabolicPair (wholePair S)
local notation "Tl" => productPairCoordinates Q.leviPair S
local notation "j" => productParabolicEquiv Q.q (p₂)

namespace ExteriorRelative
variable (d : ExteriorRelative N Q S)

/-- The first summand in the ambient Lie algebra. -/
def first : (G) →ₗ[ℂ] n :=
  d.lie.toLinearEquiv.toLinearMap.comp (LinearMap.inl ℂ (G) h)

theorem first_injective : Function.Injective d.first := by
  intro x y hxy
  exact congrArg Prod.fst (d.lie.injective
    (show d.lie (x,0) = d.lie (y,0) from hxy))

theorem radical_range :
    LinearMap.range N.radicalEmbedding = Q.u.toSubmodule.map d.first := by
  rw [N.radical_range]
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,rfl⟩ := d.parabolic.surjective z
    obtain ⟨⟨x,y⟩,rfl⟩ := (j).surjective w
    change N.projection (d.parabolic ((j) (x,y))) = 0 at hz
    rw [d.projection] at hz
    have ht : (Q.projection x,y.val) = (0,0) :=
      d.levi.injective (hz.trans (map_zero d.levi).symm)
    refine ⟨x.val,(Q.projection_kernel x).mp (congrArg Prod.fst ht),?_⟩
    change d.lie (x.val,0) = (d.parabolic ((j) (x,y))).val
    rw [d.parabolic_val,show y.val = 0 from congrArg Prod.snd ht]
  · rintro _ ⟨v,hv,rfl⟩
    let x : Q.q := ⟨v,Q.radical_le_parabolic hv⟩
    have hx : Q.projection x = 0 := (Q.projection_kernel x).mpr hv
    refine ⟨d.parabolic ((j) (x,0)),?_,d.parabolic_val x 0⟩
    change N.projection _ = 0
    rw [d.projection,hx]
    exact map_zero d.levi

/-- The product formula for the relative radical is a consequence
of the formula for the kernel of the projection. -/
def radical : Q.u ≃ₗ[ℂ] N.radical.V :=
  ((Submodule.equivMapOfInjective d.first d.first_injective Q.u.toSubmodule).trans
    (LinearEquiv.ofEq _ _ d.radical_range.symm)).trans
      (LinearEquiv.ofInjective N.radicalEmbedding N.radical_injective).symm

theorem radical_val (v : Q.u) :
    N.radicalEmbedding (d.radical v) = d.lie (v.val,0) := by
  let f := (Submodule.equivMapOfInjective d.first d.first_injective Q.u.toSubmodule).trans
    (LinearEquiv.ofEq _ _ d.radical_range.symm)
  let k := LinearEquiv.ofInjective N.radicalEmbedding N.radical_injective
  exact congrArg Subtype.val (k.apply_symm_apply (f v))

end ExteriorRelative
end ClassicalFPP.SectionFour

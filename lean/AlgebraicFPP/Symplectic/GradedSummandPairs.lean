import AlgebraicFPP.Symplectic.GradedSummandParabolic
import ClassicalFPP.RationalCoinductionProductParabolic

/-! The finer Levi subalgebra and the parabolic inside the coarser Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ B₀ B B₁ g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁]
  [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P B₀} [R.ambientPair.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
variable {I A l : Type} [CommRing I] [HopfAlgebra ℝ I]
  [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} [S.Presentation]
  {N : NestedNormalizedParabolicData R Q}
  {U : ProperThetaStableParabolic P₁ B₁} [U.ambientPair.Presentation]
open RationalComodule SectionTen
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "H" => ℂ ⊗[ℝ] g₁
local notation "C" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A)
local notation "PP" => productPairCoordinates P₁.pairCoordinates S

namespace GradedSummand
variable (d : GradedSummand R Q U S)
open RationalCoinduction
local notation "p₂" => (⊤ : LieSubalgebra ℂ l)
local notation "pq" => LieHom.range (U.q.incl.prodMap (LieSubalgebra.incl (p₂)))
local notation "j" => productParabolicEquiv U.q (p₂)

/-- Restriction of the Lie homomorphism to the finer Levi subalgebra. -/
def leviHom : (U.l × l) →ₗ⁅ℂ⁆ R.l where
  toFun x := ⟨d.incl (x.1.val,x.2), (d.levi_iff _ _).mpr x.1.property⟩
  map_add' x y := Subtype.ext (map_add d.incl (x.1.val,x.2) (y.1.val,y.2))
  map_smul' c x := Subtype.ext (map_smul d.incl c (x.1.val,x.2))
  map_lie' {x y} := Subtype.ext (LieHom.map_lie d.incl (x.1.val,x.2) (y.1.val,y.2))

theorem levi_bijective (N : NestedNormalizedParabolicData R Q) :
    Function.Bijective d.leviHom := by
  constructor
  · intro x y he
    have hh : d.incl (x.1.val,x.2) = d.incl (y.1.val,y.2) :=
      congrArg (fun w : R.l ↦ w.val) he
    have hf : (x.1.val,x.2) = (y.1.val,y.2) := d.incl_injective hh
    exact Prod.ext (Subtype.ext (congrArg (fun w : (H) × l ↦ w.1) hf))
      (congrArg (fun w : (H) × l ↦ w.2) hf)
  · intro x
    obtain ⟨⟨u,v⟩, he⟩ := d.lie.surjective ⟨x.val,N.levi_le x.property⟩
    have h : d.incl (u,v) = x.val := congrArg Subtype.val he
    have hu : u ∈ U.l := (d.levi_iff u v).mp (h.symm ▸ x.property)
    exact ⟨(⟨u,hu⟩,v),Subtype.ext h⟩

def levi (N : NestedNormalizedParabolicData R Q) : (U.l × l) ≃ₗ⁅ℂ⁆ R.l :=
  LieEquiv.ofBijective d.leviHom (d.levi_bijective N)

theorem levi_val (N : NestedNormalizedParabolicData R Q) (x : U.l) (y : l) :
    (d.levi N (x,y)).val = d.incl (x.val,y) := rfl

theorem parabolic_map (N : NestedNormalizedParabolicData R Q) :
    (pq).map d.lie.toLieHom = N.relative.parabolic := by
  rw [N.parabolic_eq]
  ext z : 1
  constructor
  · rintro ⟨w,⟨⟨x,y⟩,rfl⟩,rfl⟩
    exact d.parabolic_mem x y.val
  · intro hz
    obtain ⟨⟨x,y⟩,rfl⟩ := d.lie.surjective z
    have hx : x ∈ U.q := (d.parabolic_iff x y).mp hz
    exact ⟨(x,y),⟨(⟨x,hx⟩,⟨y,by trivial⟩),rfl⟩,rfl⟩

def parabolic (N : NestedNormalizedParabolicData R Q) : (pq) ≃ₗ⁅ℂ⁆ N.relative.parabolic :=
  d.lie.ofSubalgebras _ _ (d.parabolic_map N)

theorem parabolic_val (N : NestedNormalizedParabolicData R Q) (x : pq) :
    d.lie x.val = (d.parabolic N x).val := rfl

/-- In these coordinates the relative projection is the product of
the first projection with the identity of the second Lie algebra. -/
theorem projection (N : NestedNormalizedParabolicData R Q) (x : U.q) (y : p₂) :
    N.relative.projection (d.parabolic N ((j) (x,y))) =
      d.levi N (U.projection x, y.val) := by
  rw [N.projection_eq]
  let w : R.q := ⟨d.incl (x.val,y.val), d.parabolic_mem x y.val⟩
  let z := d.levi N (U.projection x,y.val)
  let z' := LieSubalgebra.inclusion R.levi_le_parabolic z
  have he : (w - z').val = d.incl (x.val - (U.projection x).val,0) := by
    change d.incl (x.val,y.val) - d.incl ((U.projection x).val,y.val) = _
    rw [← map_sub]
    exact congrArg d.incl (Prod.ext rfl (sub_self y.val))
  have hn : R.projection (w - z') = 0 := by
    apply (R.projection_kernel _).mpr
    rw [he]
    exact d.radical _ (complement x)
  rw [map_sub,R.projection_levis,sub_eq_zero] at hn
  exact hn

end GradedSummand
end ClassicalFPP.SectionFour

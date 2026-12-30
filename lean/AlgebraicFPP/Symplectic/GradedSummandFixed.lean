import AlgebraicFPP.Symplectic.GradedSummand
import AlgebraicFPP.Symplectic.CompactLeviAtPoint
import AlgebraicFPP.Symplectic.CoordinateStabilizer
import AlgebraicFPP.ProductPresentation

/-! The compact group of the finer Levi fixes the difference of the two gradings. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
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
local notation "i₁" => (productCoordinateInl A₁ A).toAlgHom
local notation "L₁" => ℂ ⊗[ℝ] A₁
local notation "L₂" => ℂ ⊗[ℝ] A

theorem factors_iff (N : NestedNormalizedParabolicData R Q) (p : B →ₐ[ℂ] ℂ) :
    RingHom.ker N.relative.compact.coordinate.toAlgHom.toRingHom ≤ RingHom.ker p.toRingHom ↔
    RingHom.ker R.restriction.toAlgHom.toRingHom ≤
      RingHom.ker (p.comp Q.restriction.toAlgHom).toRingHom := by
  have h (x : ℂ ⊗[ℝ] A₀) : N.relative.compact.coordinate (Q.restriction x) = R.restriction x :=
    DFunLike.congr_fun N.compact_eq x
  constructor
  · intro he x hx
    change R.restriction x = 0 at hx
    change Q.restriction x ∈ RingHom.ker p.toRingHom
    apply he
    exact (h x).trans hx
  · intro he y hy
    obtain ⟨x,rfl⟩ := Q.restriction_surjective y
    change N.relative.compact.coordinate (Q.restriction x) = 0 at hy
    change x ∈ RingHom.ker (p.comp Q.restriction.toAlgHom).toRingHom
    apply he
    exact (h x).symm.trans hy

theorem fixes_difference (N : NestedNormalizedParabolicData R Q) (p : B →ₐ[ℂ] ℂ) :
    RingHom.ker N.relative.compact.coordinate.toAlgHom.toRingHom ≤ RingHom.ker p.toRingHom ↔
      atPoint p Q.leviPair.adjoint (d.lie (U.grading.val,0)) = d.lie (U.grading.val,0) := by
  have h : atPoint (p.comp Q.restriction.toAlgHom) P.adjoint Q.grading.val =
      Q.grading.val := by
    apply (ParabolicCoordinates.fixes_iff Q _).mp
    intro x hx
    change Q.restriction x = 0 at hx
    change p (Q.restriction x) = 0
    rw [hx,map_zero]
  rw [factors_iff,ParabolicCoordinates.fixes_iff,Subtype.ext_iff,levi_adjoint_point,
    d.difference,map_sub,h,sub_left_inj]

/-- Restrict a point of the coarser compact Levi to the first factor. -/
def firstPoint (p : B →ₐ[ℂ] ℂ) : L₁ →ₐ[ℂ] ℂ :=
  (p.comp d.group.symm.toBialgHom.toAlgHom).comp (i₁)

theorem fixes_first (N : NestedNormalizedParabolicData R Q) (p : B →ₐ[ℂ] ℂ) :
    RingHom.ker N.relative.compact.coordinate.toAlgHom.toRingHom ≤ RingHom.ker p.toRingHom ↔
      atPoint (d.firstPoint p) P₁.adjoint U.grading.val = U.grading.val := by
  let q := p.comp d.group.symm.toBialgHom.toAlgHom
  have h : q.comp d.group.toBialgHom.toAlgHom = p :=
    AlgHom.ext fun z ↦ congrArg p (d.group.symm_apply_apply z)
  have he := d.full.adjoint q (U.grading.val,0)
  rw [h,ClassicalFPP.product_adjoint_atPoint] at he
  change d.lie (atPoint (d.firstPoint p) P₁.adjoint U.grading.val,
    atPoint (q.comp (productCoordinateInr A₁ A).toAlgHom) S.adjoint 0) = _ at he
  rw [map_zero] at he
  rw [d.fixes_difference,← he]
  exact ⟨fun e ↦ congrArg Prod.fst (d.lie.injective e),
    fun e ↦ congrArg d.lie (Prod.ext e rfl)⟩

end GradedSummand
end ClassicalFPP.SectionFour

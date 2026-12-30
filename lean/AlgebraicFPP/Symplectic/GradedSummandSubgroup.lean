import AlgebraicFPP.Symplectic.GradedSummandFixed
import AlgebraicFPP.Symplectic.TranslatedParabolic
import AlgebraicFPP.Symplectic.QuotientAtPoints
import ClassicalFPP.SectionTenTensorQuotient

/-! The finer compact group as the first stabilizer times the second group. -/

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
variable (a : B₁ ≃ₐc[ℂ] (ℂ ⊗[ℝ] I))
local notation "Ua" => U.translated a
local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] A)
local notation "rr" => productPairCoordinates_restrictFirst P₁.pairCoordinates S
  (ProperThetaStableParabolic.compactPairRestriction (Ua))
local notation "T₀" => productPairCoordinates (ProperThetaStableParabolic.ambientPair (Ua)) S
local notation "T₁" => productPairCoordinates (ProperThetaStableParabolic.leviPair (Ua)) S

/-- The product quotient, in coordinates of the coarser compact Levi. -/
def restrictProduct : B →ₐc[ℂ] (J) := (rr).coordinate.comp d.group.toBialgHom

theorem restrictProduct_tmul (x : L₁) (y : L₂) :
    d.restrictProduct a (d.group.symm (productCoordinateTensorEquiv A₁ A (x ⊗ₜ[ℂ] y))) =
      productCoordinateTensorEquiv I A ((Ua).restriction x ⊗ₜ[ℂ] y) := by
  change (rr).coordinate
    (d.group (d.group.symm (productCoordinateTensorEquiv A₁ A (x ⊗ₜ[ℂ] y)))) = _
  rw [d.group.apply_symm_apply,productPairCoordinates_restrictFirst_coordinate,
    productCoordinateLift_tmul,productCoordinateTensorEquiv_tmul]
  rfl

theorem restrictProduct_surjective : Function.Surjective (d.restrictProduct a) :=
  tensor_quotient_surjective
    ((productCoordinateTensorEquiv A₁ A).trans d.group.symm.toAlgEquiv)
    (productCoordinateTensorEquiv I A) (Ua).restriction.toAlgHom
    (Ua).restriction_surjective (d.restrictProduct a).toAlgHom (d.restrictProduct_tmul a)

theorem restrictProduct_ker (p : B →ₐ[ℂ] ℂ) :
    RingHom.ker (d.restrictProduct a).toAlgHom.toRingHom ≤ RingHom.ker p.toRingHom ↔
      atPoint (d.firstPoint p) P₁.adjoint U.grading.val = U.grading.val := by
  have h := tensor_quotient_ker
    ((productCoordinateTensorEquiv A₁ A).trans d.group.symm.toAlgEquiv)
    (productCoordinateTensorEquiv I A) (Ua).restriction.toAlgHom
    (Ua).restriction_surjective (d.restrictProduct a).toAlgHom (d.restrictProduct_tmul a)
    p (d.group.symm.toBialgHom.toAlgHom.comp (i₁))
    (fun x ↦ congrArg d.group.symm (productCoordinateTensorEquiv_inl A₁ A x))
  exact h.trans (ParabolicCoordinates.fixes_iff (Ua) (d.firstPoint p))

/-- The two restriction maps have the same image on complex points.
They define canonically isomorphic compact Levi groups. -/
theorem subgroup (N : NestedNormalizedParabolicData R Q) :
    ∃ b : B₀ ≃ₐc[ℂ] (J), b.toBialgHom.comp N.relative.compact.coordinate =
      (rr).coordinate.comp d.group.toBialgHom := by
  refine quotient_equiv_of_points (A := B) (B := B₀) («C» := J) N.relative.compact.coordinate (d.restrictProduct a)
    N.compact_surjective (d.restrictProduct_surjective a)
    (inferInstance : R.ambientPair.Presentation).separates
    (inferInstance : (T₀).Presentation).separates ?_
  intro p
  exact (d.fixes_first N p).trans (d.restrictProduct_ker a p).symm

end GradedSummand
end ClassicalFPP.SectionFour

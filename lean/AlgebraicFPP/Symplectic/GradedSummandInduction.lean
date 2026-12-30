import AlgebraicFPP.Symplectic.GradedSummandPairs
import AlgebraicFPP.Symplectic.GradedSummandSubgroup
import AlgebraicFPP.Symplectic.FactorInductionOfProduct
import ClassicalFPP.SectionTenRealDescent

/-! Relative cohomological induction for two gradings differing on one ideal. -/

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

section Coordinates
variable (a : B₁ ≃ₐc[ℂ] (ℂ ⊗[ℝ] I))
local notation "Ua" => U.translated a
local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] A)
local notation "rr" => productPairCoordinates_restrictFirst (A₀ := I)
  (Q₀ := (Ua).ambientPair) P₁.pairCoordinates S
  (ProperThetaStableParabolic.compactPairRestriction (Ua))
local notation "T₀" => productPairCoordinates (A₁ := I) (A₂ := A) (ProperThetaStableParabolic.ambientPair (Ua)) S
local notation "T₁" => productPairCoordinates (A₁ := I) (A₂ := A) (ProperThetaStableParabolic.leviPair (Ua)) S

theorem on_levi (N : NestedNormalizedParabolicData R Q)
    (b : B₀ ≃ₐc[ℂ] (J))
    (h : b.toBialgHom.comp N.relative.compact.coordinate =
      (rr).coordinate.comp d.group.toBialgHom) :
    Identifies (A := B₀) (B := J) (g := R.l) (h := (Ua).l × l) R.leviPair (T₁) b (d.levi N) := by
  have h₀ : Identifies (A := B₀) (B := J) (g := Q.l) (h := (H) × l) N.relative.ambientPair (T₀) b d.lie :=
    @Identifies.restricted B (C) Q.l ((H) × l) inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      Q.leviPair (PP) d.group d.lie d.full B₀ (J)
      inferInstance inferInstance inferInstance inferInstance N.relative.ambientPair (T₀)
      N.relative.compact (rr) b h
  exact h₀.subalgebras N.levi_inclusion
    (OverIdentity.prod
      (OverIdentity.of_coaction (Ua).leviPair (Ua).ambientPair (Ua).l.incl
        (Ua).levi_inclusion (Ua).levi_adjoint) (OverIdentity.id S))
    (fun _ _ he ↦ Subtype.ext (congrArg (fun z : Q.l ↦ z.val) he)) (fun _ ↦ rfl)

include a in
theorem induction_in_coordinates (N : NestedNormalizedParabolicData R Q)
    (i : U.l →ₗ⁅ℂ⁆ R.l) (hi : ∀ x, (i x).val = d.incl (x.val,0))
    (hc : ∀ x : B₁, x * x = x → x = 0 ∨ x = 1) :
    InducesOnFactor N U i (fun x ↦ d.lie (x,0)) := by
  obtain ⟨b,h⟩ := d.subgroup a N
  let F : ExteriorRelative N.relative (Ua) S :=
    { group := d.group
      subgroup := b
      lie := d.lie
      levi := d.levi N
      parabolic := d.parabolic N
      full := d.full
      on_levi := d.on_levi a N b h
      square := h
      parabolic_eq := d.parabolic_val N
      projection := d.projection N }
  exact InducesOnFactor.of_product a F hc (fun x ↦ Subtype.ext (hi x)) (fun _ ↦ rfl)

end Coordinates

/-- A direct factor of the coarser Levi carries the difference of
the gradings. Restricting the inducing module to that factor and
inducing there gives the first factor of the relative induction. -/
theorem induction (N : NestedNormalizedParabolicData R Q)
    (i : U.l →ₗ⁅ℂ⁆ R.l) (hi : ∀ x, (i x).val = d.incl (x.val,0))
    (γ : CoordinateConjugation B₁)
    (hc : ∀ x : B₁, x * x = x → x = 0 ∨ x = 1) :
    InducesOnFactor N U i (fun x ↦ d.lie (x,0)) := by
  let W := (inferInstance : U.ambientPair.Presentation)
  letI := W.pair.group.finiteType
  letI : Algebra.FiniteType ℂ B₁ :=
    Algebra.FiniteType.of_surjective W.coord.symm.toAlgEquiv.toAlgHom W.coord.symm.surjective
  obtain ⟨I₀,_,_,⟨a⟩⟩ := γ.exists_real_form
  exact d.induction_in_coordinates a.symm N i hi hc

end GradedSummand
end ClassicalFPP.SectionFour

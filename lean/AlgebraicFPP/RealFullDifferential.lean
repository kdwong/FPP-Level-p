import SharedGK.Modules.Basic
import AlgebraicFPP.RealCentralTrace
import AlgebraicFPP.RealCompactRestriction

/-! Passage from the block traces of the real general linear group
to the continuous character on the trace-zero parabolic. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxRecDepth 3200
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [R : P.Presentation] {L : GKCoordinates B l} [U : L.Presentation]


open ABPTV Langlands.RealCoveringGroups

namespace NormalizedData
variable (N : NormalizedData P L) (χ : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{0} L)

variable {J t : Type} [Group J] [LieRing t] [LieAlgebra ℂ t]
    {Q : HarishChandraPair J t} (C : ReflectionPair R.pair Q)
    {m : ℕ} (v : Fin (m+1) → ℝ) (d : Fin (m+1) → t →ₗ[ℂ] ℂ)

/-- The derivative of the product of absolute determinant powers is
independent of the scalar representative when the sum of the exponents is zero. -/
theorem degree_two_exponents (hv : ∑ i, v i = 0)
    (hd : ∀ z, C.p z = 0 → ∀ i, d i z = d 0 z)
    (x y : t) (he : C.p x = C.p y) :
    ∑ i, (v i : ℂ) * d i x = ∑ i, (v i : ℂ) * d i y := by
  have hz := hd (x-y) (by rw [map_sub,he,sub_self])
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub,← map_sub,hz]
  rw [← Finset.sum_mul,← Complex.ofReal_sum,hv,Complex.ofReal_zero,zero_mul]

variable [FiniteDimensional ℂ t] {Y : GK.{0} Q} (e : Y.V →ₗ[ℂ] Z.V)

/-- Differential of evaluation on the full flag. The trace is taken
on the preimage of the solvable radical, including the scalar direction. -/
def FullEvaluationLaw : Prop :=
  ∀ (x : t) (X : N.parabolicData.parabolic) (hx : C.p x = X.val) (y : Y.V),
    e (Y.lieAction x y) = Z.action (N.parabolicData.projection X) (e y) +
      ((1/2 : ℂ) * LinearMap.trace ℂ (N.inverseRadical C.p)
        (N.inverseRadicalAction C.p x X hx) + ∑ i, (v i : ℂ) * d i x) • e y

theorem restricted_evaluation_law
    (hc : ∀ x z : t, C.p z = 0 → ⁅x,z⁆ = 0)
    (hv : ∑ i, v i = 0) (hd : ∀ z, C.p z = 0 → ∀ i, d i z = d 0 z)
    (hχ : ∀ X : N.parabolicData.parabolic, ∃ u, C.p u = X.val ∧
      χ.differential X = ∑ i, (v i : ℂ) * d i u)
    (h : N.FullEvaluationLaw Z C v d e)
    (x : t) (X : N.parabolicData.parabolic) (hx : C.p x = X.val) (y : Y.V) :
    e (Y.lieAction x y) = Z.action (N.parabolicData.projection X) (e y) +
      (N.halfDensity.differential X + χ.differential X) • e y := by
  obtain ⟨u,hu,hw⟩ := hχ X
  rw [h x X hx y, N.halfTrace_inverseRadical C.p C.surjective hc, hw,
    degree_two_exponents C v d hv hd x u (hx.trans hu.symm)]

theorem trivial_scalar_action
    (ha : ∀ a z, C.p z = 0 → C.p (Q.adjoint a z) = 0)
    (hs : ∀ u w, (∀ k, e (Y.compactAction k u) = e (Y.compactAction k w)) → u = w)
    (hl : ∀ (x : t) (X : N.parabolicData.parabolic), C.p x = X.val → ∀ y,
      e (Y.lieAction x y) = Z.action (N.parabolicData.projection X) (e y) +
        (N.halfDensity.differential X + χ.differential X) • e y)
    (z : t) (hz : C.p z = 0) : Y.lieAction z = 0 := by
  apply LinearMap.ext
  intro y
  apply hs
  intro a
  rw [Y.isGK.2.1,hl _ 0 (ha a z hz)]
  change _ = e (Y.compactAction a (0 : Y.V))
  rw [map_zero,map_zero,map_zero]
  rw [map_zero,map_zero,map_zero,zero_add,zero_smul,add_zero]
  rfl

#print axioms restricted_evaluation_law
#print axioms trivial_scalar_action
end NormalizedData
end ClassicalFPP.OrdinaryInduction

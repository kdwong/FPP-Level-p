import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleForm
import AlgebraicFPP.ScalarCircleTypes
import AlgebraicFPP.HCInvariant

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open LieAlgebra
namespace ABPTV.ScalarCircle
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g J l C : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} (R : P.pairCoordinates.Presentation)
  [Group J] [Group C] [LieRing l] [LieAlgebra ℝ l]
  {Q : HarishChandraPair J (ℂ ⊗[ℝ] l)} (j : C →* J)
  (q : R.K × ℂˣ →* J) (p : (ℂ ⊗[ℝ] l) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g))
  (d : (ℂ ⊗[ℝ] l) →ₗ⁅ℂ⁆ ℂ)

/-- The transported form is invariant under the real group and the real Lie
algebra of the extension. The scalar direction acts by purely imaginary
scalars on the Lie algebra and by scalars of absolute value one on the group. -/
theorem hermitian_extension
    (hj : ∀ y, ∃ (k : WithConv (A →ₐ[ℝ] ℝ)) (t : ℂˣ),
      star (t : ℂ) * (t : ℂ) = 1 ∧ j y = q (realInclusion (P := P) R k,t))
    (hp : ∀ x : l, ∃ x' : g, p (1 ⊗ₜ[ℝ] x) = 1 ⊗ₜ[ℝ] x')
    (hd : ∀ x : l, star (d (1 ⊗ₜ[ℝ] x)) = -d (1 ⊗ₜ[ℝ] x))
    (X : HC.{0} R.pair) (Y : HC.{0} Q) (a : ℕ) (e : X.obj.V ≃ₗ[ℂ] Y.obj.V)
    (he : Extends q a X.obj.compactAction Y.obj.compactAction e)
    (hl : ∀ x v, Y.obj.lieAction x (e v) =
      e (X.obj.lieAction (p x) v) + ((a : ℂ) * d x) • e v)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn (P := P) R X H) :
    letI : Module ℝ Y.obj.V := Module.restrictScalars ℝ ℂ Y.obj.V
    letI : IsScalarTower ℝ ℂ Y.obj.V := IsScalarTower.restrictScalars ℝ ℂ Y.obj.V
    IsHermitianHarishChandraModule Q j Y.obj.compactAction Y.obj.lieAction
      (transport e H) := by
  letI : Module ℝ Y.obj.V := Module.restrictScalars ℝ ℂ Y.obj.V
  letI : IsScalarTower ℝ ℂ Y.obj.V := IsScalarTower.restrictScalars ℝ ℂ Y.obj.V
  refine ⟨Y.obj.isHC_iff.mp Y.property,⟨⟨fun v w ↦ hH.2.1.1.eq (e.symm v) (e.symm w)⟩,
    ?_,?_⟩,nondegenerate e H hH.2.2⟩
  · intro y
    obtain ⟨k,t,ht,hkt⟩ := hj y
    have hta : star ((t : ℂ) ^ a) * (t : ℂ) ^ a = 1 := by
      rw [star_pow,← mul_pow,ht,one_pow]
    refine compact_scalar e H (X.obj.compactAction (realInclusion (P := P) R k))
      (Y.obj.compactAction (j y)) (hH.2.1.2.1 k) _ hta ?_
    rw [hkt]
    exact he _ _
  · intro x
    obtain ⟨x',hx⟩ := hp x
    have hax : star ((a : ℂ) * d (1 ⊗ₜ[ℝ] x)) = -((a : ℂ) * d (1 ⊗ₜ[ℝ] x)) := by
      rw [star_mul,star_natCast,hd,neg_mul,mul_comm]
    refine lie_scalar e H (X.obj.lieAction (1 ⊗ₜ[ℝ] x')) (Y.obj.lieAction (1 ⊗ₜ[ℝ] x))
      (hH.2.1.2.2 x') _ hax ?_
    intro v
    rw [hl,hx]

end ABPTV.ScalarCircle
end ClassicalFPP

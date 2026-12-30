import SharedGK.Modules.Basic
import AlgebraicFPP.PairPullback
import AlgebraicFPP.ScalarCircleMultiplicityRestriction
import AlgebraicFPP.ScalarCircleExtension

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J g l : Type} [Group K] [Group J] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]

namespace ScalarCircle
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l}
  (r : PairHom H Q) (q : K × ℂˣ →* J) (p : l →ₗ⁅ℂ⁆ g)
  (d : l →ₗ⁅ℂ⁆ ℂ) (a : ℕ)

/-- Scalar degree of the compact action with respect to the indicated
quotient presentation. -/
def HasDegree (X : GK.{0} Q) : Prop :=
  ∀ t : ℂˣ, ∀ v, X.compactAction (q (1,t)) v = (t : ℂ) ^ a • v

theorem degree_action (hr : ∀ k, r.hom k = q (k,1)) (X : GK.{0} Q)
    (hx : HasDegree q a X) (k : K) (t : ℂˣ) (v : X.V) :
    X.compactAction (q (k,t)) v = (t : ℂ) ^ a • (r.restrict.obj X).compactAction k v := by
  have hh : q (k,t) = q (1,t) * r.hom k := by
    rw [hr,← map_mul]
    simp
  rw [hh,map_mul,Module.End.mul_apply,hx]
  rfl

/-- Simplicity and admissibility are preserved on restriction to the
determinant-one pair when the remaining direction acts by a scalar. -/
theorem simple_restriction (hr : ∀ k, r.hom k = q (k,1))
    (hq : Quotient H.group Q.group q) (X : HC.{0} Q) (hX : Simple X)
    (hx : HasDegree q a X.obj)
    (hl : ∀ x v, X.obj.lieAction x v =
      X.obj.lieAction (r.lie (p x)) v + ((a : ℂ) * d x) • v) :
    ∃ Y : HC.{0} H, Simple Y ∧ Y.obj = r.restrict.obj X.obj := by
  let M := r.restrict.obj X.obj
  have he : Extends q a M.compactAction X.obj.compactAction (LinearEquiv.refl ℂ X.obj.V) :=
    degree_action r q a hr X.obj hx
  have hm := he.finite hq (X.obj.isHC_iff.mp X.property).2.1
  have hi := (GK.simple_iff X.obj).mp ((HC.simple_iff X).mp hX)
  have hs : IsSimpleModule (jointActionAlgebra M.compactAction M.lieAction) M.V := by
    letI : Nontrivial X.obj.V := IsSimpleModule.nontrivial
      (jointActionAlgebra X.obj.compactAction X.obj.lieAction) X.obj.V
    letI : Nontrivial M.V := (inferInstance : Nontrivial X.obj.V)
    apply (isSimpleModule_jointActionModule_iff M.compactAction M.lieAction).mpr
    intro W hK hL
    apply (isSimpleModule_jointActionModule_iff X.obj.compactAction X.obj.lieAction).mp hi W
    · intro j v hv
      obtain ⟨⟨k,t⟩,rfl⟩ := hq.onto j
      change X.obj.compactAction (q (k,t)) v ∈ W
      rw [degree_action r q a hr X.obj hx]
      exact W.smul_mem _ (hK k v hv)
    · intro x v hv
      change X.obj.lieAction x v ∈ W
      rw [hl]
      exact W.add_mem (hL (p x) v hv) (W.smul_mem _ hv)
  have hc := (isHarishChandraModule_iff_of_simple H _ _ hs).mpr ⟨M.isGK,hm⟩
  let Y : HC.{0} H := ⟨M,M.isHC_iff.mpr hc⟩
  exact ⟨Y,(HC.simple_iff Y).mpr ((GK.simple_iff M).mpr hs),rfl⟩

end ScalarCircle
end ABPTV
end ClassicalFPP

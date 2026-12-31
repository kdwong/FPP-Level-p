import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneShortRoots

/-! The action of the two opposite compact short roots on a moving plane. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 460000

namespace ClassicalFPP.SectionSeven.LeadingTerm
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing
variable {J I : Type} [DecidableEq J] [Fintype J]


variable [DecidableEq I] (p : I × Bool ↪ J) (c : J) (hc : ∀ z, c ≠ p z)

def oppositeSpin (i : I) :=
  skewUnit c (p (i,false)) + Complex.I • skewUnit c (p (i,true))

include hc in
theorem bracket_axis (i j : I) (hne : i ≠ j) :
    ⁅oppositeSpin p c j,pair p i j⁆ = extended p c i := by
  have he (v w : Bool) : ⁅skewUnit c (p (j,w)), symmetricUnit (p (i,v)) (p (j,v))⁆ =
      if v = w then symmetricUnit (p (i,v)) c else 0 := by
    have hn : p (i,v) ≠ p (j,w) := fun h ↦ hne (congrArg Prod.fst (p.injective h))
    rw [symmetricUnit_comm,skew_symmetric_commutator (hc _).symm hn,if_neg (hc _).symm,
      sub_zero,symmetricUnit_comm]
    simp
  rw [oppositeSpin,pair,extended,add_lie,smul_lie,lie_add,lie_add,he,he,he,he]
  simp

open scoped ComplexConjugate
theorem cross_real (i j : I) (s t : J) :
    conj (cross p i j s t) = cross p i j s t := by
  simp [cross,symmetricUnit,Matrix.single_apply]

theorem short_real_part (i j : I) (s t : J) :
    let B := pair p i j + Complex.I • cross p i j
    B s t + conj (B s t) = (2:ℂ) * pair p i j s t := by
  have ha : conj (pair p i j s t) = pair p i j s t := by
    simp [pair,symmetricUnit,Matrix.single_apply]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,Complex.conj_I,
    ha,cross_real]
  ring

#print axioms bracket_axis
end ClassicalFPP.SectionSeven.LeadingTerm

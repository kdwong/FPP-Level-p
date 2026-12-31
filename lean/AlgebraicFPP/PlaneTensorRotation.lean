import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTensorEntry
import AlgebraicFPP.RealPlaneTensorPoints

/-! Plane weights on the simultaneous eigenspaces of the inducing representation. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

namespace PlaneTensor
open SectionFour.RealPlane OrdinaryInduction
open SectionNine.TypeBD.Matrices.PlaneSigns
variable {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B l} [ρ : P.Presentation] {Z : Representations.{0} P}
  {k : Fin r → ℕ} {p : Fin r → l →ₗ⁅ℂ⁆ planeLie}
  {c : Fin r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {χ : GroupLike ℂ B} (T : DiscretePlaneTensorRealization Z k p c χ)

def index (a : Fin r → ℤˣ) (n : Fin r → ℕ) : Fin r → Bool × ℕ :=
  fun i ↦ (decide (a i = 1),n i)

theorem sign_index (a : Fin r → ℤˣ) (n : Fin r → ℕ) (i : Fin r) :
    sign (index a n i).1 = (a i).val := by
  rcases Int.units_eq_one_or (a i) with h|h <;> simp [index,sign,h]

theorem index_onto (u : Fin r → Bool × ℕ) : ∃ a n, index a n = u := by
  refine ⟨fun i ↦ if (u i).1 then 1 else -1,fun i ↦ (u i).2,?_⟩
  funext i
  refine Prod.ext ?_ rfl
  by_cases hs : (u i).1 = true
  · simp [index,hs]
  simp [index,Bool.eq_false_iff.mpr hs]

theorem rotation (H : l) (i : Fin r)
    (hp : ∀ j, p j H = if j = i then (2:ℂ) • planeH else 0)
    (u : Fin r → Bool × ℕ) :
    Z.action H (T.basis u) =
      (2 * planeDiscreteWeight (k i) (u i).1 (u i).2) • T.basis u := by
  rw [T.lie, Finset.sum_eq_single i]
  · rw [hp,if_pos rfl,map_smul,planeDiscreteLieAction_H, LinearMap.smul_apply,
      planeDiscreteH_basis,map_smul,map_smul,planeDiscreteBasis,Finsupp.linearCombination_single,
      one_smul,Prod.mk.eta,Function.update_eq_self,smul_smul]
  · intro j _ h
    rw [hp,if_neg h,map_zero,LinearMap.zero_apply,map_zero]
  · simp

theorem rotate_entry (H : l) (i : Fin r)
    (hp : ∀ j, p j H = if j = i then (2:ℂ) • planeH else 0)
    (a : Fin r → ℤˣ) (n : Fin r → ℕ) (z : Z.V ⊗[ℂ] W) :
    entry T.basis (index a n) ((Z.action H).rTensor W z) =
      ((2 * stringWeight k a n i : ℤ) : ℂ) • entry T.basis (index a n) z := by
  apply entry_left
  intro u
  rw [rotation T H i hp,map_smul,smul_eq_mul]
  by_cases hu : u = index a n
  · subst u
    apply congrArg (· * _)
    rcases Int.units_eq_one_or (a i) with h|h <;>
      simp [planeDiscreteWeight,index,stringWeight,h]
  simp [Basis.coord_apply,Ne.symm hu]

#print axioms rotate_entry
end PlaneTensor
end ClassicalFPP.SectionSeven

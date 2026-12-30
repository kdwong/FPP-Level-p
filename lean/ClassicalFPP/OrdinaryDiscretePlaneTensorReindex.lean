import ClassicalFPP.OrdinaryDiscretePlaneTensor

/-! Reindexing the factors of the prescribed tensor of discrete planes. -/

noncomputable section

open Module
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

open SectionFour.RealPlane

variable {B g I J : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : GKCoordinates B g} [P.Presentation] {X : Representations P}
  {k : I → ℕ} {plane : I → g →ₗ⁅ℂ⁆ planeLie}
  {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B} {χ : GroupLike ℂ B}

/-- A bijection of the index sets preserves the prescribed Lie action
and full rational compact action on the discrete-plane tensor. -/
def reindex (Z : DiscretePlaneTensorRealization X k plane compact χ) (e : J ≃ I) :
    DiscretePlaneTensorRealization X (k ∘ e) (plane ∘ e) (compact ∘ e) χ where
  basis := Z.basis.reindex (e.arrowCongr (Equiv.refl (Bool × ℕ))).symm
  lie U w := by
    let E := e.arrowCongr (Equiv.refl (Bool × ℕ))
    change X.action U ((Z.basis.reindex E.symm) w) = _
    rw [Basis.reindex_apply, Equiv.symm_symm, Z.lie]
    apply Fintype.sum_equiv e.symm
    intro i
    have hw : (E w) i = w (e.symm i) := rfl
    have hmap : (fun j ↦ Z.basis (Function.update (E w) i j)) =
        fun j ↦ (Z.basis.reindex E.symm) (Function.update w (e.symm i) j) := by
      funext j
      rw [Basis.reindex_apply, Equiv.symm_symm]
      congr 1
      funext p
      by_cases hp : p = i
      · subst p
        simp [E, Equiv.arrowCongr_apply, Function.update_self]
      · have hne : e.symm p ≠ e.symm i := fun h ↦ hp (e.symm.injective h)
        simp [E, Equiv.arrowCongr_apply, Function.update_of_ne hp, Function.update_of_ne hne]
    rw [hmap, hw]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  coaction w := by
    let E := e.arrowCongr (Equiv.refl (Bool × ℕ))
    let T := e.arrowCongr (Equiv.refl Bool)
    change X.coact ((Z.basis.reindex E.symm) w) = _
    rw [Basis.reindex_apply, Equiv.symm_symm, Z.coaction]
    apply Fintype.sum_equiv T.symm
    intro t
    rw [Basis.reindex_apply, Equiv.symm_symm]
    have hb :
        (fun i ↦ (t i, (E w i).2)) = E (fun j ↦ (T.symm t j, (w j).2)) := by
      funext i
      change (t i, (w (e.symm i)).2) = (t (e (e.symm i)), (w (e.symm i)).2)
      rw [Equiv.apply_symm_apply]
    rw [hb]
    congr 1
    rw [← e.prod_comp]
    apply congrArg ((χ : B) * ·)
    apply Finset.prod_congr rfl
    intro j _
    change compact (e j) (planeOrthogonalPowerCoefficient
      (k (e j) + 2 * (w (e.symm (e j))).2) (t (e j)) (w (e.symm (e j))).1) = _
    rw [Equiv.symm_apply_apply]
    rfl

end ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

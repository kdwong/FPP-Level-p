import ClassicalFPP.SymmetricHomogeneousPoints

/-! Symmetric coordinates induced by a prescribed defining linear equivalence. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P)
  [FiniteDimensional ℂ X.V] {W : Type*} [AddCommGroup W] [Module ℂ W]
  (e : X.V ≃ₗ[ℂ] W) (n : ℕ)

/-- A prescribed defining equivalence identifies the homogeneous
coefficient with the literal symmetric power of the target space. -/
def symmetricHomogeneousCoordinatesEquiv :
    (symmetricHomogeneous X n).V ≃ₗ[ℂ] Sym[ℂ]^n W :=
  (symmetricPowerHomogeneousEquiv X n).symm.trans (symmetricPowerLinearEquiv e n)

theorem symmetricHomogeneousCoordinatesEquiv_tprod (v : Fin n → X.V) :
    symmetricHomogeneousCoordinatesEquiv X e n
      (symmetricPowerHomogeneousMap X n (SymmetricPower.tprod ℂ v)) =
      SymmetricPower.tprod ℂ (e ∘ v) := by
  change symmetricPowerLinearEquiv e n
    ((symmetricPowerHomogeneousEquiv X n).symm
      ((symmetricPowerHomogeneousEquiv X n) (SymmetricPower.tprod ℂ v))) = _
  rw [LinearEquiv.symm_apply_apply, symmetricPowerLinearEquiv_tprod]

theorem symmetricHomogeneousCoordinatesEquiv_symm_tprod (v : Fin n → W) :
    ((symmetricHomogeneousCoordinatesEquiv X e n).symm (SymmetricPower.tprod ℂ v)).val =
      ∏ j, SymmetricAlgebra.ι ℂ X.V (e.symm (v j)) := by
  have h : (symmetricHomogeneousCoordinatesEquiv X e n).symm (SymmetricPower.tprod ℂ v) =
      symmetricPowerHomogeneousMap X n (SymmetricPower.tprod ℂ (fun j ↦ e.symm (v j))) := by
    apply (symmetricHomogeneousCoordinatesEquiv X e n).injective
    rw [LinearEquiv.apply_symm_apply, symmetricHomogeneousCoordinatesEquiv_tprod]
    congr 1
    funext j
    exact (e.apply_symm_apply (v j)).symm
  rw [h, symmetricPowerHomogeneousMap_tprod]

private theorem symmetricEquiv_natural (f : Module.End ℂ X.V) (z : Sym[ℂ]^n X.V) :
    symmetricPowerLinearEquiv e n (symmetricPowerLinearMap f n z) =
      symmetricPowerLinearMap (e.conj f) n (symmetricPowerLinearEquiv e n z) := by
  have h : (symmetricPowerLinearEquiv e n).toLinearMap.comp (symmetricPowerLinearMap f n) =
      (symmetricPowerLinearMap (e.conj f) n).comp (symmetricPowerLinearEquiv e n).toLinearMap := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) X.V)
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, symmetricPowerLinearMap_tprod,
      symmetricPowerLinearEquiv_tprod]
    congr 1
    funext j
    change e (f (v j)) = e (f (e.symm (e (v j))))
    rw [e.symm_apply_apply]
  exact LinearMap.congr_fun h z

/-- The prescribed symmetric coordinates intertwine the full point
action with the symmetric power of the defining point action. -/
theorem symmetricHomogeneousCoordinatesEquiv_atPoint (p : B →ₐ[ℂ] ℂ)
    (a : (symmetricHomogeneous X n).V) :
    symmetricHomogeneousCoordinatesEquiv X e n
        (atPoint p (symmetricHomogeneous X n).coaction a) =
      symmetricPowerLinearMap (e.conj (atPoint p X.coaction)) n
        (symmetricHomogeneousCoordinatesEquiv X e n a) := by
  change symmetricPowerLinearEquiv e n
    ((symmetricPowerHomogeneousEquiv X n).symm
      (atPoint p (symmetricHomogeneous X n).coaction a)) = _
  rw [symmetricPowerHomogeneousEquiv_symm_atPoint]
  exact symmetricEquiv_natural X e n (atPoint p X.coaction)
    ((symmetricPowerHomogeneousEquiv X n).symm a)

end ClassicalFPP.Representations

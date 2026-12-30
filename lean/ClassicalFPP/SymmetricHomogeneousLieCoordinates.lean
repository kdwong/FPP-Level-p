import ClassicalFPP.SymmetricHomogeneousCoordinates

/-! The full Lie action in prescribed symmetric tensor coordinates. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The differential of the symmetric power: an endomorphism is applied
in each tensor factor in turn, and the resulting tensors are summed. -/
def symmetricPowerDerivation (T : Module.End ℂ V) (n : ℕ) :
    Module.End ℂ (Sym[ℂ]^n V) :=
  (exists_symmetricPower_factor_sum T n).choose

@[simp] theorem symmetricPowerDerivation_tprod (T : Module.End ℂ V) (n : ℕ)
    (v : Fin n → V) :
    symmetricPowerDerivation T n (SymmetricPower.tprod ℂ v) =
      ∑ i, SymmetricPower.tprod ℂ (Function.update v i (T (v i))) :=
  (exists_symmetricPower_factor_sum T n).choose_spec v

private theorem extension_prod (T : Module.End ℂ V) (n : ℕ) (v : Fin n → V) :
    SymmetricAlgebraDerivation.extension T (∏ j, SymmetricAlgebra.ι ℂ V (v j)) =
      ∑ i, ∏ j, SymmetricAlgebra.ι ℂ V (Function.update v i (T (v i)) j) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have hzero (j : Fin n) : Function.update v 0 (T (v 0)) j.succ = v j.succ := by simp
    have hhead (i : Fin n) : Function.update v i.succ (T (v i.succ)) 0 = v 0 :=
      Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
    have htail (i j : Fin n) :
        Function.update v i.succ (T (v i.succ)) j.succ =
          Function.update (fun j : Fin n ↦ v j.succ) i (T (v i.succ)) j := by
      by_cases h : j = i
      · subst j; simp
      · simp [Function.update_of_ne h, Function.update_of_ne (Fin.succ_injective n |>.ne h)]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Derivation.leibniz,
      SymmetricAlgebraDerivation.extension_ι, smul_eq_mul,
      Function.update_self, hzero, hhead, htail]
    rw [ih (fun j : Fin n ↦ v j.succ), Finset.mul_sum]
    ring

theorem symmetricPowerDerivation_inclusion (T : Module.End ℂ V) (n : ℕ)
    (z : Sym[ℂ]^n V) :
    SymmetricPowerAlgebra.inclusion n (symmetricPowerDerivation T n z) =
      SymmetricAlgebraDerivation.extension T (SymmetricPowerAlgebra.inclusion n z) := by
  have h : (SymmetricPowerAlgebra.inclusion n).comp (symmetricPowerDerivation T n) =
      (SymmetricAlgebraDerivation.extension T).toLinearMap.comp
        (SymmetricPowerAlgebra.inclusion n) := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) V)
    intro v
    simp only [LinearMap.comp_apply, symmetricPowerDerivation_tprod, map_sum,
      SymmetricPowerAlgebra.inclusion_tprod]
    exact (extension_prod T n v).symm
  exact LinearMap.congr_fun h z

/-- A prescribed linear equivalence intertwines the full symmetric
differentials of conjugate endomorphisms. -/
theorem symmetricPowerDerivation_natural (e : V ≃ₗ[ℂ] W) (T : Module.End ℂ V)
    (n : ℕ) (z : Sym[ℂ]^n V) :
    symmetricPowerLinearEquiv e n (symmetricPowerDerivation T n z) =
      symmetricPowerDerivation (e.conj T) n (symmetricPowerLinearEquiv e n z) := by
  classical
  have h : (symmetricPowerLinearEquiv e n).toLinearMap.comp (symmetricPowerDerivation T n) =
      (symmetricPowerDerivation (e.conj T) n).comp (symmetricPowerLinearEquiv e n).toLinearMap := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) V)
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, symmetricPowerDerivation_tprod,
      map_sum, symmetricPowerLinearEquiv_tprod]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext j
    by_cases hji : j = i
    · subst j
      simp [Function.comp_def]
    · simp [Function.comp_def, Function.update_of_ne hji]
  exact LinearMap.congr_fun h z

namespace Representations

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P)
  [FiniteDimensional ℂ X.V] (e : X.V ≃ₗ[ℂ] W) (n : ℕ)

/-- The canonical homogeneous inclusion intertwines the actual Lie
action with the symmetric differential of the defining Lie action. -/
theorem symmetricPowerHomogeneousMap_action (x : g) (z : Sym[ℂ]^n X.V) :
    (symmetricHomogeneous X n).action x (symmetricPowerHomogeneousMap X n z) =
      symmetricPowerHomogeneousMap X n (symmetricPowerDerivation (X.action x) n z) := by
  apply Subtype.ext
  change SymmetricAlgebraDerivation.extension (X.action x)
    (SymmetricPowerAlgebra.inclusion n z) =
      SymmetricPowerAlgebra.inclusion n (symmetricPowerDerivation (X.action x) n z)
  exact (symmetricPowerDerivation_inclusion (X.action x) n z).symm

/-- In the prescribed symmetric tensor coordinates, every Lie element
acts by the symmetric differential of its defining coordinate action. -/
theorem symmetricHomogeneousCoordinatesEquiv_action (x : g)
    (a : (symmetricHomogeneous X n).V) :
    symmetricHomogeneousCoordinatesEquiv X e n ((symmetricHomogeneous X n).action x a) =
      symmetricPowerDerivation (e.conj (X.action x)) n
        (symmetricHomogeneousCoordinatesEquiv X e n a) := by
  let H := symmetricPowerHomogeneousEquiv X n
  have h : (symmetricHomogeneous X n).action x a =
      H (symmetricPowerDerivation (X.action x) n (H.symm a)) := by
    have h₀ := symmetricPowerHomogeneousMap_action X n x (H.symm a)
    change (symmetricHomogeneous X n).action x (H (H.symm a)) =
      H (symmetricPowerDerivation (X.action x) n (H.symm a)) at h₀
    simpa only [H.apply_symm_apply] using h₀
  rw [h]
  change symmetricPowerLinearEquiv e n
    (H.symm (H (symmetricPowerDerivation (X.action x) n (H.symm a)))) = _
  rw [H.symm_apply_apply]
  exact symmetricPowerDerivation_natural e (X.action x) n (H.symm a)

end Representations
end ClassicalFPP

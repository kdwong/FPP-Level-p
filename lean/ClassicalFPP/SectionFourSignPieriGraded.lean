import ClassicalFPP.SectionFourSignPieri
import ClassicalFPP.ExteriorVolumeDuality

/-! The Pieri multiplication in the homogeneous exterior powers used in Proposition 4.5. -/

noncomputable section

open scoped TensorProduct
open Module

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "∧[" k "]" V => (⋀[ℂ]^k V)

private def orderedExteriorMultiplication (V : Type*) [AddCommGroup V] [Module ℂ V] (a b : ℕ) :
    ((∧[1] V) ⊗[ℂ] (∧[1] V)) ⊗[ℂ] ((∧[a] V) ⊗[ℂ] (∧[b] V)) →ₗ[ℂ]
      (∧[1 + a] V) ⊗[ℂ] (∧[1 + b] V) :=
  (TensorProduct.map (TensorProduct.lift wedgeProduct) (TensorProduct.lift wedgeProduct)).comp
    (TensorProduct.tensorTensorTensorComm ℂ (∧[1] V) (∧[1] V) (∧[a] V) (∧[b] V)).toLinearMap

/-- Symmetric multiplication by two degree-one exterior vectors on the
two homogeneous exterior factors. -/
def gradedSignPieri (V : Type*) [AddCommGroup V] [Module ℂ V] (a b : ℕ) :
    ((∧[1] V) ⊗[ℂ] (∧[1] V)) ⊗[ℂ] ((∧[a] V) ⊗[ℂ] (∧[b] V)) →ₗ[ℂ]
      (∧[1 + a] V) ⊗[ℂ] (∧[1 + b] V) :=
  orderedExteriorMultiplication V a b +
    (orderedExteriorMultiplication V a b).comp
      (TensorProduct.map (TensorProduct.comm ℂ (∧[1] V) (∧[1] V)).toLinearMap LinearMap.id)

theorem gradedSignPieri_tmul {a b : ℕ} (u v : ∧[1] V) (x : ∧[a] V) (y : ∧[b] V) :
    gradedSignPieri V a b ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y)) =
      wedgeProduct u x ⊗ₜ[ℂ] wedgeProduct v y + wedgeProduct v x ⊗ₜ[ℂ] wedgeProduct u y := by
  simp only [gradedSignPieri, orderedExteriorMultiplication, LinearMap.add_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul,
    TensorProduct.map_tmul, TensorProduct.lift.tmul, TensorProduct.comm_tmul, LinearMap.id_apply]

/-- The homogeneous map commutes with a common linear change on all four factors. -/
theorem gradedSignPieri_natural (f : V →ₗ[ℂ] W) (a b : ℕ) :
    (TensorProduct.map (exteriorPower.map (1 + a) f) (exteriorPower.map (1 + b) f)).comp
        (gradedSignPieri V a b) =
      (gradedSignPieri W a b).comp (TensorProduct.map
        (TensorProduct.map (exteriorPower.map 1 f) (exteriorPower.map 1 f))
        (TensorProduct.map (exteriorPower.map a f) (exteriorPower.map b f))) := by
  apply TensorProduct.ext'
  intro u x
  induction u using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
  | tmul u v =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul x y =>
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, gradedSignPieri_tmul,
        map_add, wedgeProduct_natural]

/-- Inclusion into the exterior algebra recovers the multiplication
operator used to compute the moving sign value. -/
theorem gradedSignPieri_inclusion {a b : ℕ} (u v : ∧[1] V) (x : ∧[a] V) (y : ∧[b] V) :
    TensorProduct.map (∧[1 + a] V).subtype (∧[1 + b] V).subtype
        (gradedSignPieri V a b ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y))) =
      exteriorPieriOperator (u : ExteriorAlgebra ℂ V) v
        ((x : ExteriorAlgebra ℂ V) ⊗ₜ[ℂ] (y : ExteriorAlgebra ℂ V)) := by
  simp only [gradedSignPieri_tmul, map_add, TensorProduct.map_tmul, Submodule.subtype_apply,
    wedgeProduct_coe, exteriorPieriOperator_tmul]

/-- A moving axis omitted by both initial monomials gives a nonzero
Pieri value in the actual homogeneous exterior degrees. -/
theorem gradedSignPieri_moving_value_ne_zero {I : Type*} [LinearOrder I] {a b : ℕ}
    (B : Basis I ℂ V) (S : Set.powersetCard I a) (T : Set.powersetCard I b) (D : Finset I)
    (hD : ∃ i ∈ D, i ∉ S.val ∧ i ∉ T.val) :
    let e (i : I) := B.exteriorPower 1 (⟨{i}, by simp⟩ : Set.powersetCard I 1)
    gradedSignPieri V a b
      (∑ i ∈ D, (e i ⊗ₜ[ℂ] e i) ⊗ₜ[ℂ]
        (B.exteriorPower a S ⊗ₜ[ℂ] B.exteriorPower b T)) ≠ 0 := by
  intro e hz
  let m := TensorProduct.map (∧[1 + a] V).subtype (∧[1 + b] V).subtype
  have h := congrArg m hz
  rw [map_zero, map_sum, map_sum] at h
  apply signPieriOperator_moving_value_ne_zero B S.val T.val D hD
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
  rw [gradedSignPieri_inclusion]
  simp only [← ExteriorAlgebra.basis_eq_coe_basis B S, ← ExteriorAlgebra.basis_eq_coe_basis B T,
    e, ← ExteriorAlgebra.basis_eq_coe_basis]

/-- The moving axis omitted by both columns gives a nonzero coordinate
in the corresponding two enlarged exterior columns. -/
theorem gradedSignPieri_moving_coordinate_ne_zero {I : Type*} [LinearOrder I] {a b : ℕ}
    (B : Basis I ℂ V) (S : Set.powersetCard I a) (T : Set.powersetCard I b) (D : Finset I)
    (j : I) (hj : j ∈ D) (hjS : j ∉ S.val) (hjT : j ∉ T.val)
    (S' : Set.powersetCard I (1 + a)) (T' : Set.powersetCard I (1 + b))
    (hS' : S'.val = insert j S.val) (hT' : T'.val = insert j T.val) :
    let e (i : I) := B.exteriorPower 1 (⟨{i}, by simp⟩ : Set.powersetCard I 1)
    ((B.exteriorPower (1 + a)).tensorProduct (B.exteriorPower (1 + b))).coord (S', T')
      (gradedSignPieri V a b
        (∑ i ∈ D, (e i ⊗ₜ[ℂ] e i) ⊗ₜ[ℂ]
          (B.exteriorPower a S ⊗ₜ[ℂ] B.exteriorPower b T))) ≠ 0 := by
  intro e
  let m := TensorProduct.map (∧[1 + a] V).subtype (∧[1 + b] V).subtype
  let C := (B.exteriorPower (1 + a)).tensorProduct (B.exteriorPower (1 + b))
  let P := (B.ExteriorAlgebra.tensorProduct B.ExteriorAlgebra).coord (S'.val, T'.val)
  have hc : P.comp m = C.coord (S', T') := by
    apply C.ext
    rintro ⟨U, W⟩
    have heval : (P.comp m) (C (U, W)) =
        P ((B.ExteriorAlgebra.tensorProduct B.ExteriorAlgebra) (U.val, W.val)) := by
      rw [LinearMap.comp_apply, show C (U, W) =
        B.exteriorPower (1 + a) U ⊗ₜ[ℂ] B.exteriorPower (1 + b) W from
          Basis.tensorProduct_apply' _ _ _, TensorProduct.map_tmul,
        Submodule.subtype_apply, Submodule.subtype_apply,
        ← ExteriorAlgebra.basis_eq_coe_basis B U, ← ExteriorAlgebra.basis_eq_coe_basis B W,
        Basis.tensorProduct_apply']
    rw [heval]
    change P ((B.ExteriorAlgebra.tensorProduct B.ExteriorAlgebra) (U.val, W.val)) =
      C.coord (S', T') (C (U, W))
    simp only [P, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    have he : (U.val, W.val) = (S'.val, T'.val) ↔ (U, W) = (S', T') := by
      simp only [Prod.mk.injEq, Subtype.ext_iff]
    simp only [he]
  change C.coord (S', T') _ ≠ 0
  rw [← hc, LinearMap.comp_apply, map_sum, map_sum]
  have h := splitSymplectic_sign_witness_coordinate_ne_zero B S.val T.val D j hj hjS hjT
  rw [← hS', ← hT'] at h
  change P _ ≠ 0 at h
  refine (congrArg P (Finset.sum_congr rfl fun i _ ↦ ?_)).trans_ne h
  rw [gradedSignPieri_inclusion]
  simp only [← ExteriorAlgebra.basis_eq_coe_basis B S, ← ExteriorAlgebra.basis_eq_coe_basis B T,
    e, ← ExteriorAlgebra.basis_eq_coe_basis, exteriorPieriOperator_self_tmul]

end ClassicalFPP.SectionFour

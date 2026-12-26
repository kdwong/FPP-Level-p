import ClassicalFPP.EnvelopingDiagonalTensorFree
import Mathlib.LinearAlgebra.Contraction

noncomputable section

open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g M W : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W]
  [Module (UniversalEnvelopingAlgebra ℂ g) M]
  [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) M]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Hom representation from a finite-dimensional representation to a free
enveloping module is free. The Lie action is specified by its usual evaluation formula. -/
theorem envelopingHom_free [Module.Free U M]
    (τ : g →ₗ⁅ℂ⁆ Module.End ℂ W) (α : g →ₗ⁅ℂ⁆ Module.End ℂ (W →ₗ[ℂ] M))
    (hα : ∀ (x : g) (f : W →ₗ[ℂ] M) (w : W),
      α x f w = (ι x) • f w - f (τ x w)) :
    let β := UniversalEnvelopingAlgebra.lift ℂ α
    letI := Module.compHom (W →ₗ[ℂ] M) β.toRingHom
    Module.Free U (W →ₗ[ℂ] M) := by
  intro β
  let _ : LieRingModule g W := LieRingModule.compLieHom W τ
  let _ : LieModule ℂ g W := LieModule.compLieHom W τ
  let τd := UniversalEnvelopingAlgebra.lift ℂ (LieModule.toEnd ℂ g (Module.Dual ℂ W))
  let δ := envelopingDiagonalTensorAction (Algebra.lsmul ℂ ℂ M) τd
  let aδ : Module U (M ⊗[ℂ] Module.Dual ℂ W) := Module.compHom _ δ.toRingHom
  let _ : SMul U (M ⊗[ℂ] Module.Dual ℂ W) := aδ.toSMul
  let _ : MulAction U (M ⊗[ℂ] Module.Dual ℂ W) := aδ.toMulAction
  let _ : Module U (M ⊗[ℂ] Module.Dual ℂ W) := aδ
  let _ : IsScalarTower ℂ U (M ⊗[ℂ] Module.Dual ℂ W) :=
    IsScalarTower.of_algebraMap_smul (R := ℂ) (A := U) (M := M ⊗[ℂ] Module.Dual ℂ W) (by
      intro c z
      change δ (algebraMap ℂ U c) z = c • z
      rw [AlgHom.commutes]
      rfl)
  let _ : Module.Free U (M ⊗[ℂ] Module.Dual ℂ W) := envelopingDiagonalTensor_free τd
  let aβ : Module U (W →ₗ[ℂ] M) := Module.compHom _ β.toRingHom
  let _ : SMul U (W →ₗ[ℂ] M) := aβ.toSMul
  let _ : MulAction U (W →ₗ[ℂ] M) := aβ.toMulAction
  let _ : Module U (W →ₗ[ℂ] M) := aβ
  let _ : IsScalarTower ℂ U (W →ₗ[ℂ] M) :=
    IsScalarTower.of_algebraMap_smul (R := ℂ) (A := U) (M := W →ₗ[ℂ] M) (by
      intro c f
      change β (algebraMap ℂ U c) f = c • f
      rw [AlgHom.commutes]
      rfl)
  let e : M ⊗[ℂ] Module.Dual ℂ W ≃ₗ[ℂ] W →ₗ[ℂ] M :=
    (TensorProduct.comm ℂ M (Module.Dual ℂ W)).trans (dualTensorHomEquiv ℂ W M)
  have he (v : M) (f : Module.Dual ℂ W) (w : W) : e (v ⊗ₜ[ℂ] f) w = f w • v := rfl
  have hβ (x : g) : β (ι x) = α x := UniversalEnvelopingAlgebra.lift_ι_apply ℂ α x
  let e' : M ⊗[ℂ] Module.Dual ℂ W ≃ₗ[U] W →ₗ[ℂ] M :=
    { toEquiv := e.toEquiv
      map_add' := e.map_add
      map_smul' := map_smul_of_map_ι_smul e.toLinearMap (by
        intro x z
        change e (δ (ι x) z) = β (ι x) (e z)
        rw [hβ]
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add y z hy hz => simp only [map_add, hy, hz]
        | tmul v f =>
          rw [envelopingDiagonalTensorAction_ι_tmul, UniversalEnvelopingAlgebra.lift_ι_apply]
          apply LinearMap.ext
          intro w
          rw [map_add, LinearMap.add_apply, he, he, hα, he, he]
          change f w • ((ι x) • v) + (-f (τ x w)) • v =
            (ι x) • (f w • v) - f (τ x w) • v
          rw [smul_comm (ι x) (f w) v, neg_smul, sub_eq_add_neg]) }
  exact Module.Free.of_equiv e'

end ClassicalFPP

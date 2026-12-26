import ClassicalFPP.EnvelopingTensorTranslation
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP

variable {g M W : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

local instance diagonalFreeTensorAddCommGroup {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] : AddCommGroup (A ⊗[ℂ] B) := TensorProduct.addCommGroup

/-- The diagonal enveloping action on a tensor product, obtained from the coproduct. -/
def envelopingDiagonalTensorAction (σ : U →ₐ[ℂ] Module.End ℂ M)
    (τ : U →ₐ[ℂ] Module.End ℂ W) : U →ₐ[ℂ] Module.End ℂ (M ⊗[ℂ] W) :=
  (Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map σ τ)).comp envelopingCoproduct

theorem envelopingDiagonalTensorAction_ι_tmul (σ : U →ₐ[ℂ] Module.End ℂ M)
    (τ : U →ₐ[ℂ] Module.End ℂ W) (x : g) (v : M) (w : W) :
    envelopingDiagonalTensorAction σ τ (ι x) (v ⊗ₜ[ℂ] w) =
      σ (ι x) v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] τ (ι x) w := by
  simp only [envelopingDiagonalTensorAction, AlgHom.comp_apply, envelopingCoproduct_ι, map_add,
    Algebra.TensorProduct.map_tmul, map_one, Module.endTensorEndAlgHom_apply, LinearMap.add_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply]

private theorem algebraAction_isScalarTower {R X : Type*} [Semiring R] [Algebra ℂ R]
    [AddCommGroup X] [Module ℂ X] (φ : R →ₐ[ℂ] Module.End ℂ X) :
    letI := Module.compHom X φ.toRingHom
    IsScalarTower ℂ R X := by
  let _ : Module R X := Module.compHom X φ.toRingHom
  apply IsScalarTower.of_algebraMap_smul (R := ℂ) (A := R) (M := X)
  intro c x
  change φ (algebraMap ℂ R c) x = c • x
  rw [AlgHom.commutes]
  rfl

variable [Module (UniversalEnvelopingAlgebra ℂ g) M]
  [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) M]

attribute [local irreducible] envelopingDiagonalTensorAction envelopingTensorTranslationEquiv

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem diagonalTensor_free_of_equiv (e : U ⊗[ℂ] V ≃ₗ[U] M)
    (τ : U →ₐ[ℂ] Module.End ℂ W) :
    let δ := envelopingDiagonalTensorAction (Algebra.lsmul ℂ ℂ M) τ
    letI := Module.compHom (M ⊗[ℂ] W) δ.toRingHom
    Module.Free U (M ⊗[ℂ] W) := by
  classical
  intro δ
  let aδ : Module U (M ⊗[ℂ] W) := Module.compHom _ δ.toRingHom
  let _ : SMul U (M ⊗[ℂ] W) := aδ.toSMul
  let _ : MulAction U (M ⊗[ℂ] W) := aδ.toMulAction
  let _ : Module U (M ⊗[ℂ] W) := aδ
  let _ : IsScalarTower ℂ U (M ⊗[ℂ] W) := algebraAction_isScalarTower δ
  let ρ : U →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) := (Module.End.lTensorAlgHom ℂ W V).comp τ
  let T := envelopingTensorTranslationEquiv (g := g) (W := V ⊗[ℂ] W) ρ
  let S : U ⊗[ℂ] (V ⊗[ℂ] W) ≃ₗ[ℂ] M ⊗[ℂ] W :=
    (TensorProduct.assoc ℂ U V W).symm.trans (TensorProduct.congr (e.restrictScalars ℂ) (.refl ℂ W))
  let A (x : g) := (LinearMap.mul ℂ U (ι x)).rTensor (V ⊗[ℂ] W)
  let B (x : g) := (ρ (ι x)).lTensor U
  have hT (x : g) : T.toLinearMap.comp (A x) = (A x + B x).comp T.toLinearMap := by
    dsimp only [T]
    rw [envelopingTensorTranslationEquiv_toLinearMap]
    apply TensorProduct.ext'
    intro a w
    change envelopingTensorTranslation ρ LinearMap.id ((ι x * a) ⊗ₜ[ℂ] w) =
      (A x) (envelopingTensorTranslation ρ LinearMap.id (a ⊗ₜ[ℂ] w)) +
        (B x) (envelopingTensorTranslation ρ LinearMap.id (a ⊗ₜ[ℂ] w))
    exact envelopingTensorTranslation_ι_mul ρ a x w
  have hS_tmul (a : U) (v : V) (w : W) :
      S (a ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) = e (a ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w := by
    simp only [S, LinearEquiv.trans_apply, TensorProduct.assoc_symm_tmul,
      TensorProduct.congr_tmul, LinearEquiv.restrictScalars_apply, LinearEquiv.refl_apply]
  have hS (x : g) : S.toLinearMap.comp (A x + B x) = (δ (ι x)).comp S.toLinearMap := by
    apply TensorProduct.ext'
    intro a z
    induction z using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul v w =>
      change S (((ι x * a) ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) +
        (a ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] τ (ι x) w))) = δ (ι x) (S (a ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)))
      have hδ (v : M) (w : W) : δ (ι x) (v ⊗ₜ[ℂ] w) =
          (ι x • v) ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] τ (ι x) w :=
        envelopingDiagonalTensorAction_ι_tmul (Algebra.lsmul ℂ ℂ M) τ x v w
      rw [map_add, hS_tmul, hS_tmul, hS_tmul, hδ]
      have he := e.map_smul (ι x) (a ⊗ₜ[ℂ] v)
      change e ((ι x * a) ⊗ₜ[ℂ] v) = ι x • e (a ⊗ₜ[ℂ] v) at he
      rw [he]
  let F := T.trans S
  let F' : U ⊗[ℂ] (V ⊗[ℂ] W) ≃ₗ[U] M ⊗[ℂ] W :=
    { toEquiv := F.toEquiv
      map_add' := F.map_add
      map_smul' := map_smul_of_map_ι_smul F.toLinearMap (by
        intro x z
        change S (T (A x z)) = δ (ι x) (S (T z))
        exact (congrArg S (LinearMap.congr_fun (hT x) z)).trans
          (LinearMap.congr_fun (hS x) (T z))) }
  exact Module.Free.of_equiv F'

/-- Tensoring a free enveloping module with any representation retains
freeness for the diagonal enveloping action. -/
theorem envelopingDiagonalTensor_free [Module.Free U M] (τ : U →ₐ[ℂ] Module.End ℂ W) :
    let δ := envelopingDiagonalTensorAction (Algebra.lsmul ℂ ℂ M) τ
    letI := Module.compHom (M ⊗[ℂ] W) δ.toRingHom
    Module.Free U (M ⊗[ℂ] W) := by
  let I := Module.Free.ChooseBasisIndex U M
  exact diagonalTensor_free_of_equiv
    ((TensorProduct.finsuppScalarRight ℂ U U I).trans (Module.Free.chooseBasis U M).repr.symm) τ

end ClassicalFPP

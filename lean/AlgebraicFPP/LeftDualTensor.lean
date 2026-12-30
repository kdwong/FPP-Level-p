import ClassicalFPP.ParabolicLeviTensorPolynomial
import ClassicalFPP.PairFiniteDual
import Mathlib.LinearAlgebra.Contraction

/-! Evaluation on a finite-dimensional module and the contragredient action. -/

noncomputable section

open UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g E V M : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]
  (d : g →ₗ⁅ℂ⁆ Module.End ℂ E) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ M)

/-- The contragredient Lie action on the algebraic dual. -/
def contragredientLie : g →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ E) :=
  letI := LieRingModule.compLieHom E d
  letI := LieModule.compLieHom E d
  LieModule.toEnd ℂ g (Module.Dual ℂ E)

variable [FiniteDimensional ℂ E]

/-- Dualizing a weight basis reverses every weight. -/
theorem contragredientLie_basis {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I ℂ E) (x : g) (a : I → ℂ)
    (h : ∀ i, d x (b i) = -(a i) • b i) (i : I) :
    contragredientLie d x (b.dualBasis i) = a i • b.dualBasis i := by
  apply b.ext
  intro j
  change -b.dualBasis i (d x (b j)) = (a i • b.dualBasis i) (b j)
  rw [h, map_smul, neg_smul, neg_neg, LinearMap.smul_apply]
  by_cases e : i = j
  · subst j
    rfl
  · simp [Module.Basis.dualBasis_apply_self, e]

local notation "D" => diagonalTensorLieAction (contragredientLie d) σ

private theorem equivariant_contraction (x : g) (w : Module.Dual ℂ E ⊗[ℂ] V) (y : E) :
    dualTensorHom ℂ E V (D x w) y =
      σ x (dualTensorHom ℂ E V w y) - dualTensorHom ℂ E V w (d x y) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
    abel
  | tmul f v =>
    rw [diagonalTensorLieAction_tmul, map_add, LinearMap.add_apply,
      dualTensorHom_apply, dualTensorHom_apply, dualTensorHom_apply, dualTensorHom_apply,
      map_smul]
    change -(f (d x y)) • v + _ = _
    rw [neg_smul, sub_eq_add_neg, add_comm]

/-- Equivariant evaluation with values in V realizes a homomorphism to
the diagonal tensor product of the dual of E with V. The assertion also
holds for the enveloping algebra. -/
theorem dualTensorEvaluation (F : M →ₗ[ℂ] E →ₗ[ℂ] V)
    (h : ∀ (x : g) (m : M) (y : E), F (ρ x m) y = σ x (F m y) - F m (d x y)) :
    ∃ T : M →ₗ[ℂ] Module.Dual ℂ E ⊗[ℂ] V, (∀ m, T m = 0 → F m = 0) ∧
      ∀ (u : UniversalEnvelopingAlgebra ℂ g) m,
        T (lift ℂ ρ u m) = lift ℂ D u (T m) := by
  let e := dualTensorHomEquiv ℂ E V
  let T := e.symm.toLinearMap.comp F
  have ht (m : M) : dualTensorHom ℂ E V (T m) = F m := e.apply_symm_apply (F m)
  refine ⟨T, fun m hm ↦ (ht m).symm.trans (by rw [hm, map_zero]), ?_⟩
  intro u m
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing m with
  | «ι» x =>
    rw [lift_ι_apply, lift_ι_apply]
    apply e.injective
    apply LinearMap.ext
    intro y
    change dualTensorHom ℂ E V (T (ρ x m)) y = dualTensorHom ℂ E V (D x (T m)) y
    rw [ht, equivariant_contraction, ht, h]
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      map_smul]
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, hu, hv]
  | mul u v hu hv =>
    simp only [map_mul, Module.End.mul_apply, hu, hv]

end ClassicalFPP.ABPTV

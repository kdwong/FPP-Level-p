import ClassicalFPP.CompactHighestVectorType
import ClassicalFPP.PairTensorAdjunction
import Mathlib.Algebra.Lie.TensorProduct

/-! Descent of highest weights along the compact tensor--dual correspondence. -/

noncomputable section

open CategoryTheory LieAlgebra LieModule ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false

namespace ClassicalFPP.CartanPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation] (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (D : CompactWeightData P)

local notation "K" => P.compactLiePair hA

/-- If tensoring an irreducible Lie module with a rational compact
representation admits a nonzero Lie map into a second rational compact
representation, its highest weight occurs in a rational compact type. -/
theorem exists_compactType_of_nonzero_lieTensorMap
    {M : Type u} [AddCommGroup M] [Module ℂ M]
    [LieRingModule P.k M] [LieModule ℂ P.k M] [LieModule.IsIrreducible ℂ P.k M]
    (T W : Representations.{u} K) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ W.V]
    (μ : Module.Dual ℂ D.h) (v : M)
    (hv : IsHighestWeightVector D.h (positiveRootSubalgebra D.h D.positiveElement) μ v)
    (f : M ⊗[ℂ] T.V →ₗ[ℂ] W.V) (hf : f ≠ 0)
    (hLie : ∀ (x : P.k) (m : M) (t : T.V),
      f (⁅x, m⁆ ⊗ₜ[ℂ] t + m ⊗ₜ[ℂ] T.action x t) = W.action x (f (m ⊗ₜ[ℂ] t))) :
    ∃ δ : CompactType A₀, D.IsHighestWeight δ μ := by
  let Y := Representations.tensorProduct W (Representations.finiteDualModule hA T) hA
  let e : Y.V ≃ₗ[ℂ] (T.V →ₗ[ℂ] W.V) := Representations.tensorDualEval hA T W
  let j : M →ₗ[ℂ] Y.V := e.symm.toLinearMap.comp (TensorProduct.curry f)
  have hj (m : M) (t : T.V) : e (j m) t = f (m ⊗ₜ[ℂ] t) := by
    change e (e.symm (TensorProduct.curry f m)) t = _
    rw [e.apply_symm_apply]
    rfl
  have hcov (x : P.k) (m : M) : j ⁅x, m⁆ = Y.action x (j m) := by
    apply e.injective
    apply LinearMap.ext
    intro t
    change e (j ⁅x, m⁆) t = e (Y.action x (j m)) t
    rw [Representations.tensorDualEval_action, hj, hj, hj, eq_sub_iff_add_eq, ← map_add]
    exact hLie x m t
  letI : LieRingModule P.k Y.V := LieRingModule.compLieHom _ Y.action
  letI : LieModule ℂ P.k Y.V := LieModule.compLieHom _ Y.action
  let J : M →ₗ⁅ℂ,P.k⁆ Y.V :=
    { toLinearMap := j
      map_lie' := by
        intro x m
        exact hcov x m }
  have hker : J.ker ≠ ⊤ := by
    intro htop
    apply hf
    apply TensorProduct.ext'
    intro m t
    have hm : m ∈ J.ker := htop.symm ▸ LieSubmodule.mem_top m
    have hz : j m = 0 := LieModuleHom.mem_ker.mp hm
    rw [← hj, hz, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  have hinj : Function.Injective J := (LieModuleHom.ker_eq_bot J).mp
    ((IsSimpleOrder.eq_bot_or_eq_top J.ker).resolve_right hker)
  have hv' : j v ≠ 0 := fun h ↦ hv.1 (hinj (h.trans j.map_zero.symm))
  letI : FiniteDimensional ℂ Y.V :=
    inferInstanceAs (FiniteDimensional ℂ (W.V ⊗[ℂ] Module.Dual ℂ T.V))
  apply P.exists_compactType_of_finite_rational_highestVector hA D Y μ (j v) hv'
  · intro H
    have hH := (LieModule.mem_weightSpace _ _).mp hv.2.1 H
    change ⁅(H : P.k), v⁆ = μ H • v at hH
    rw [← hcov, hH, map_smul]
  · intro X
    rw [← hcov, hv.2.2 X X.property, map_zero]

end ClassicalFPP.CartanPair

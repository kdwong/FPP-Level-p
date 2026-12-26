import ClassicalFPP.SymmetricHomogeneousLieCoordinates

/-! Cartan eigenfunctionals on symmetric powers. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

namespace ClassicalFPP

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The diagonal symmetric functional associated with a covector:
on a pure tensor it is the product of the values of that covector. -/
def symmetricPowerDiagonalFunctional (φ : Module.Dual ℂ V) (k : ℕ) :
    Module.Dual ℂ (Sym[ℂ]^k V) :=
  (exists_symmetricPower_diagonal_evaluation (V := V) k).choose φ

@[simp] theorem symmetricPowerDiagonalFunctional_tprod
    (φ : Module.Dual ℂ V) (k : ℕ) (v : Fin k → V) :
    symmetricPowerDiagonalFunctional φ k (SymmetricPower.tprod ℂ v) = ∏ i, φ (v i) :=
  (exists_symmetricPower_diagonal_evaluation (V := V) k).choose_spec.1 φ v

/-- An eigenfunctional of a defining endomorphism induces an
eigenfunctional of its full symmetric differential, with the eigenvalue
multiplied by the symmetric degree. Degree zero is included. -/
theorem symmetricPowerDiagonalFunctional_derivation
    (φ : Module.Dual ℂ V) (T : Module.End ℂ V) (a : ℂ)
    (hφ : ∀ v, φ (T v) = a * φ v) (k : ℕ) (z : Sym[ℂ]^k V) :
    symmetricPowerDiagonalFunctional φ k (symmetricPowerDerivation T k z) =
      ((k : ℂ) * a) * symmetricPowerDiagonalFunctional φ k z := by
  classical
  let F := symmetricPowerDiagonalFunctional φ k
  have he : F.comp (symmetricPowerDerivation T k) = ((k : ℂ) * a) • F := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin k) V)
    intro v
    simp only [LinearMap.comp_apply, symmetricPowerDerivation_tprod, map_sum,
      LinearMap.smul_apply, smul_eq_mul]
    have hu (i : Fin k) :
        F (SymmetricPower.tprod ℂ (Function.update v i (T (v i)))) =
          a * F (SymmetricPower.tprod ℂ v) := by
      simp only [F, symmetricPowerDiagonalFunctional_tprod]
      have hf : (fun j : Fin k ↦ φ (Function.update v i (T (v i)) j)) =
          Function.update (fun j : Fin k ↦ φ (v j)) i (a * φ (v i)) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp only [Function.update_self, hφ]
        · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      rw [hf]
      simpa only [MultilinearMap.mkPiAlgebra_apply, smul_eq_mul, Function.update_eq_self] using
        (MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).map_update_smul
          (fun j ↦ φ (v j)) i a (φ (v i))
    simp only [hu, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  exact LinearMap.congr_fun he z

end ClassicalFPP

import ClassicalFPP.KoszulExteriorOperators
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Nonvanishing of the exterior operations used in Proposition 6.4.
These assertions concern actual exterior powers. Identification with the
harmonic Schur constituent and its compact projection is a further assertion. -/

noncomputable section
open scoped Classical BigOperators TensorProduct
open ClassicalFPP.LieCochain

namespace ClassicalFPP.SectionSix

variable {I W : Type*} [DecidableEq I] [AddCommGroup W] [Module ℂ W]

theorem exterior_basis_product_ne_zero (b : Module.Basis I ℂ W) {n : ℕ}
    (v : Fin n → I) (hv : Function.Injective v) :
    exteriorPower.ιMulti ℂ n (fun j ↦ b (v j)) ≠ 0 := by
  have hm : Matrix.of (fun i j : Fin n ↦ b.coord (v j) (b (v i))) = 1 := by
    ext i j
    simp [Module.Basis.coord_apply, Finsupp.single_apply, hv.eq_iff, Matrix.one_apply, eq_comm]
  have hp : exteriorPower.pairingDual ℂ W n
      (exteriorPower.ιMulti ℂ n (fun j ↦ b.coord (v j)))
      (exteriorPower.ιMulti ℂ n (fun j ↦ b (v j))) = 1 := by
    rw [exteriorPower.pairingDual_ιMulti_ιMulti, hm, Matrix.det_one]
  intro hz
  rw [hz, map_zero] at hp
  exact zero_ne_one hp

theorem exterior_insertion_ne_zero (b : Module.Basis I ℂ W) {n : ℕ}
    (v : Fin n → I) (hv : Function.Injective v) (i : I) (hi : ∀ j, i ≠ v j) :
    exteriorInsertion (b i) n (exteriorPower.ιMulti ℂ n (fun j ↦ b (v j))) ≠ 0 := by
  rw [exteriorInsertion_apply]
  have he : Matrix.vecCons (b i) (fun j ↦ b (v j)) = fun j ↦ b (Matrix.vecCons i v j) := by
    funext j
    exact Fin.cases rfl (fun _ ↦ rfl) j
  rw [he]
  apply exterior_basis_product_ne_zero b (Matrix.vecCons i v)
  intro j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · intro k
    refine Fin.cases (fun _ ↦ rfl) (fun k hk ↦ ?_) k
    exact False.elim (hi k hk)
  · intro k
    refine Fin.cases (fun hk ↦ ?_) (fun k hk ↦ ?_) k
    · exact False.elim (hi j hk.symm)
    · exact congrArg Fin.succ (hv hk)

theorem exterior_insertion_eq_zero (b : Module.Basis I ℂ W) {n : ℕ}
    (v : Fin n → I) (i : I) (hi : ∃ j, v j = i) :
    exteriorInsertion (b i) n (exteriorPower.ιMulti ℂ n (fun j ↦ b (v j))) = 0 := by
  obtain ⟨j, hj⟩ := hi
  rw [exteriorInsertion_apply]
  apply (exteriorPower.ιMulti ℂ (n + 1)).map_eq_zero_of_eq _ (i := 0) (j := j.succ)
  · simp [hj]
  · intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_zero, Fin.val_succ] at hv
    omega

theorem exterior_contraction_eq_zero (b : Module.Basis I ℂ W) {n : ℕ}
    (v : Fin (n + 1) → I) (i : I) (hi : ∀ j, i ≠ v j) :
    exteriorContraction (b.coord i) n
      (exteriorPower.ιMulti ℂ (n + 1) (fun j ↦ b (v j))) = 0 := by
  rw [exteriorContraction_apply]
  apply Finset.sum_eq_zero
  intro j _
  have he : b.coord i (b (v j)) = 0 := by simp [Module.Basis.coord_apply, hi j, (hi j).symm]
  rw [he, zero_smul, smul_zero]

theorem exterior_contraction_first (b : Module.Basis I ℂ W) {n : ℕ}
    (v : Fin n → I) (i : I) (hi : ∀ j, i ≠ v j) :
    exteriorContraction (b.coord i) n
      (exteriorPower.ιMulti ℂ (n + 1) (Matrix.vecCons (b i) (fun j ↦ b (v j)))) =
        exteriorPower.ιMulti ℂ n (fun j ↦ b (v j)) := by
  rw [exteriorContraction_apply, Fin.sum_univ_succ]
  have hsum : (∑ j : Fin n, (-1 : ℤ) ^ (j.succ : ℕ) •
      ((b.coord i) (Matrix.vecCons (b i) (fun j ↦ b (v j)) j.succ) •
        exteriorPower.ιMulti ℂ n
          (j.succ.removeNth (Matrix.vecCons (b i) (fun j ↦ b (v j)))))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have he : b.coord i (b (v j)) = 0 := by simp [Module.Basis.coord_apply, hi j, (hi j).symm]
    simp only [Matrix.cons_val_succ, he, zero_smul, smul_zero]
  rw [hsum]
  simp [Module.Basis.coord_apply]

theorem exterior_contraction_first_ne_zero (b : Module.Basis I ℂ W) {n : ℕ}
    (v : Fin n → I) (hv : Function.Injective v) (i : I) (hi : ∀ j, i ≠ v j) :
    exteriorContraction (b.coord i) n
      (exteriorPower.ιMulti ℂ (n + 1) (Matrix.vecCons (b i) (fun j ↦ b (v j)))) ≠ 0 := by
  rw [exterior_contraction_first b v i hi]
  exact exterior_basis_product_ne_zero b v hv

/-- A complementary exterior tensor annihilated by the chosen operation
cannot cancel its nonzero value on the first tensor. -/
theorem exterior_operation_on_complementary_sum
    {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (T : A →ₗ[ℂ] B) (u w : A) (hu : T u ≠ 0) (hw : T w = 0) (C : ℂ) :
    T (u + C • w) = T u ∧ T (u + C • w) ≠ 0 := by
  have he : T (u + C • w) = T u := by simp only [map_add, map_smul, hw, smul_zero, add_zero]
  exact ⟨he, he ▸ hu⟩

/-- Independent large-row axes prevent cancellation in the moving tensor. -/
theorem independent_axes_sum_ne_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Fintype I] (b : Module.Basis I ℂ W) (c : I → ℂ) (w : I → E)
    (i : I) (hc : c i ≠ 0) (hw : w i ≠ 0) :
    (∑ j, c j • (b j ⊗ₜ[ℂ] w j)) ≠ 0 := by
  let T : W ⊗[ℂ] E →ₗ[ℂ] E :=
    (TensorProduct.lid ℂ E).toLinearMap.comp (TensorProduct.map (b.coord i) LinearMap.id)
  have he : T (∑ j, c j • (b j ⊗ₜ[ℂ] w j)) = c i • w i := by
    simp [T, Module.Basis.coord_apply, Finsupp.single_apply]
  intro hz
  rw [hz, map_zero] at he
  exact smul_ne_zero hc hw he.symm

end ClassicalFPP.SectionSix

import AlgebraicFPP.InvariantExtension
import ClassicalFPP.SymmetricPowerSums

/-! Restricting a homogeneous polynomial to a finite-dimensional diagonal section. -/
noncomputable section
open scoped Classical TensorProduct Real
set_option autoImplicit false
set_option maxHeartbeats 540000
namespace ClassicalFPP.ABPTV
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {n : ℕ}
  {f : Module.Dual ℂ (Sym[ℂ]^n g)} {X : g}

variable {ι : Type} [Fintype ι]

theorem polynomial_diagonal (φ : (ι → ℂ) →ₗ[ℂ] g) (f : Module.Dual ℂ (Sym[ℂ]^n g)) :
    (fun x ↦ diagonalValue f (φ x)) ∈
      Algebra.adjoin ℂ (Set.range (fun i : ι ↦ fun x : ι → ℂ ↦ x i)) := by
  classical
  let B := f.compMultilinearMap (SymmetricPower.tprod ℂ (ι := Fin n) (M := g))
  let e : ι → g := fun i ↦ φ (Pi.single i 1)
  let A := Algebra.adjoin ℂ (Set.range (fun i : ι ↦ fun x : ι → ℂ ↦ x i))
  have he (x : ι → ℂ) : φ x = ∑ i, x i • e i := by
    have hx : x = ∑ i, x i • Pi.single i (1 : ℂ) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    exact (congrArg φ hx).trans (by simp only [map_sum,map_smul,e])
  have h : (fun x ↦ diagonalValue f (φ x)) =
      ∑ r : Fin n → ι, (∏ j, (fun x : ι → ℂ ↦ x (r j))) *
        algebraMap ℂ ((ι → ℂ) → ℂ) (B (e ∘ r)) := by
    funext x
    change B (fun _ ↦ φ x) = _
    rw [he,B.map_sum (fun _ i ↦ x i • e i),Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [B.map_smul_univ (fun j ↦ x (r j)) (fun j ↦ e (r j)),
      Pi.mul_apply,Finset.prod_apply,smul_eq_mul]
    rfl
  rw [h]
  refine A.sum_mem fun r _ ↦ A.mul_mem (A.prod_mem fun j _ ↦ ?_) (A.algebraMap_mem _)
  exact Algebra.subset_adjoin ⟨r j,rfl⟩

/-- A polynomial invariant on the diagonal under every permutation is a
polynomial in the power traces of the diagonal coordinates. -/
theorem polynomial_diagonal_mem (φ : (ι → ℂ) →ₗ[ℂ] g) (f : Module.Dual ℂ (Sym[ℂ]^n g))
    (h : ∀ (σ : Equiv.Perm ι) (x : ι → ℂ),
      diagonalValue f (φ (x ∘ σ)) = diagonalValue f (φ x)) :
    (fun x ↦ diagonalValue f (φ x)) ∈
      Algebra.adjoin ℂ (Set.range (PowerSums.power (ι := ι))) :=
  PowerSums.mem_adjoin (polynomial_diagonal φ f) h

end ClassicalFPP.ABPTV

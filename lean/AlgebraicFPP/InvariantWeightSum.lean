import AlgebraicFPP.InvariantExtension
import Mathlib.Analysis.Complex.Exponential

/-! Weight decomposition for an infinitesimally invariant form. -/
noncomputable section
open scoped Classical TensorProduct Real
set_option autoImplicit false
set_option maxHeartbeats 540000
namespace ClassicalFPP.ABPTV
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {n : ℕ}
  {f : Module.Dual ℂ (Sym[ℂ]^n g)} {X : g}

/-- An invariant multilinear form vanishes on weight vectors whose
weights have nonzero sum. -/
theorem InvariantAt.weight_sum (hf : InvariantAt f X) (v : Fin n → g)
    (a : Fin n → ℂ) (h : ∀ i, ⁅X,v i⁆ = a i • v i) :
    (∑ i, a i) * f (SymmetricPower.tprod ℂ v) = 0 := by
  let B := f.compMultilinearMap (SymmetricPower.tprod ℂ (ι := Fin n) (M := g))
  rw [Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl ?_) (hf v)
  intro i _
  change a i * B v = B (Function.update v i ⁅X,v i⁆)
  rw [h i,B.map_update_smul,Function.update_eq_self,smul_eq_mul]

/-- Invariance on an arbitrary finite sum of adjoint eigenvectors. -/
theorem InvariantAt.diagonal_exp {ι : Type} [Fintype ι] (hf : InvariantAt f X)
    (v : ι → g) (a : ι → ℂ) (h : ∀ i, ⁅X,v i⁆ = a i • v i) (t : ℂ) :
    diagonalValue f (∑ i, Complex.exp (t * a i) • v i) =
      diagonalValue f (∑ i, v i) := by
  let B := f.compMultilinearMap (SymmetricPower.tprod ℂ (ι := Fin n) (M := g))
  change B (fun _ ↦ ∑ i, Complex.exp (t * a i) • v i) = B (fun _ ↦ ∑ i, v i)
  rw [B.map_sum (fun _ i ↦ Complex.exp (t * a i) • v i), B.map_sum (fun _ i ↦ v i)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [B.map_smul_univ (fun i ↦ Complex.exp (t * a (r i))) (fun i ↦ v (r i)),
     ← Complex.exp_sum, ← Finset.mul_sum]
  rcases mul_eq_zero.mp (hf.weight_sum (v ∘ r) (a ∘ r) (fun i ↦ h (r i))) with ha | hv
  · change (∑ i, a (r i)) = 0 at ha
    rw [ha,mul_zero,Complex.exp_zero,one_smul]
  · change B (fun i ↦ v (r i)) = 0 at hv
    rw [hv,smul_zero]

end ClassicalFPP.ABPTV

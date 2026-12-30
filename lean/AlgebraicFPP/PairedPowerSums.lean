import AlgebraicFPP.PairedPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Even power sums for a symmetric polynomial on opposite weight pairs. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {n : ℕ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

def precomposeSquares (ι : Type) : ((ι → ℂ) → ℂ) →ₐ[ℂ] ((ι → ℂ) → ℂ) where
  toFun f x := f (fun i ↦ x i ^ 2)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- The two opposite weight directions on each axis, together with
permutations of the axes, reduce the polynomial to even power sums. -/
theorem paired_polynomial_mem (f : Module.Dual ℂ (Sym[ℂ]^n g)) (e : ι × Bool → g)
    (he : ∀ j, ∃ X : g, InvariantAt f X ∧ ∀ i, ⁅X,e i⁆ = pairedWeight j i • e i)
    (hs : ∀ (σ : Equiv.Perm ι) (x : ι → ℂ),
      diagonalValue f (∑ i, x (σ i.1) • e i) = diagonalValue f (∑ i, x i.1 • e i))
    (A : Subalgebra ℂ ((ι → ℂ) → ℂ))
    (ha : ∀ m : ℕ, (fun x : ι → ℂ ↦ ∑ i, (x i ^ 2) ^ m) ∈ A) :
    (fun x : ι → ℂ ↦ diagonalValue f (∑ i, x i.1 • e i)) ∈ A := by
  obtain ⟨P,hP,hx⟩ := paired_polynomial f e he
  have hsym (σ : Equiv.Perm ι) (z : ι → ℂ) : P (z ∘ σ) = P z := by
    choose x hx' using fun i ↦ IsAlgClosed.exists_pow_nat_eq (z i) zero_lt_two
    have h₁ : z ∘ σ = (fun i ↦ (x ∘ σ) i ^ 2) := funext fun i ↦ (hx' (σ i)).symm
    have h₂ : z = (fun i ↦ x i ^ 2) := funext fun i ↦ (hx' i).symm
    exact (congrArg P h₁).trans ((hx (x ∘ σ)).symm.trans ((hs σ x).trans
      ((hx x).trans (congrArg P h₂.symm))))
  have hle : Algebra.adjoin ℂ (Set.range (PowerSums.power (ι := ι))) ≤
      A.comap (precomposeSquares ι) := by
    apply Algebra.adjoin_le
    rintro _ ⟨m,rfl⟩
    exact ha m
  rw [show (fun x : ι → ℂ ↦ diagonalValue f (∑ i, x i.1 • e i)) =
    precomposeSquares ι P from funext hx]
  exact hle (PowerSums.mem_adjoin hP hsym)

end ABPTV

end ClassicalFPP

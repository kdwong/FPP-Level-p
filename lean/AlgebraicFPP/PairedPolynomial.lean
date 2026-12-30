import AlgebraicFPP.InvariantWeightSum
import ClassicalFPP.SymmetricPowerSums

/-! Polynomial restriction on pairs of opposite weights. -/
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

def pairedWeight (j : ι) (i : ι × Bool) : ℂ :=
  (if i = (j,false) then 1 else 0) - (if i = (j,true) then 1 else 0)

def pairedCount (r : Fin n → ι × Bool) (j : ι) (b : Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ r i = (j,b)).card

theorem pairedCount_eq (r : Fin n → ι × Bool) (j : ι)
    (h : ∑ i, pairedWeight j (r i) = 0) : pairedCount r j false = pairedCount r j true := by
  have h' : (pairedCount r j false : ℂ) - pairedCount r j true = 0 := by
    simpa only [pairedWeight,Finset.sum_sub_distrib,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,mul_one,pairedCount] using h
  exact Nat.cast_injective (R := ℂ) (sub_eq_zero.mp h')

theorem paired_product (x : ι → ℂ) (r : Fin n → ι × Bool)
    (hr : ∀ j, pairedCount r j false = pairedCount r j true) :
    (∏ i, x (r i).1) = ∏ j, (x j ^ 2) ^ pairedCount r j false := by
  rw [← Finset.prod_fiberwise' Finset.univ r (fun i ↦ x i.1),Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Fintype.prod_bool,Finset.prod_const]
  change x j ^ pairedCount r j true * x j ^ pairedCount r j false = _
  rw [hr,← sq,← pow_mul,← pow_mul,Nat.mul_comm]

variable (f : Module.Dual ℂ (Sym[ℂ]^n g)) (e : ι × Bool → g)

/-- Under the independent opposite weight actions only monomials
with equally many occurrences of the two directions survive. -/
theorem paired_polynomial
    (he : ∀ j, ∃ X : g, InvariantAt f X ∧ ∀ i, ⁅X,e i⁆ = pairedWeight j i • e i) :
    ∃ P : (ι → ℂ) → ℂ,
      P ∈ Algebra.adjoin ℂ (Set.range (fun i : ι ↦ fun x : ι → ℂ ↦ x i)) ∧
        ∀ x : ι → ℂ, diagonalValue f (∑ i, x i.1 • e i) = P (fun i ↦ x i ^ 2) := by
  let B := f.compMultilinearMap (SymmetricPower.tprod ℂ (ι := Fin n) (M := g))
  let A := Algebra.adjoin ℂ (Set.range (fun i : ι ↦ fun x : ι → ℂ ↦ x i))
  let P : (ι → ℂ) → ℂ := ∑ r : Fin n → ι × Bool,
    (∏ j, (fun x : ι → ℂ ↦ x j) ^ pairedCount r j false) *
      algebraMap ℂ ((ι → ℂ) → ℂ) (B (e ∘ r))
  refine ⟨P,A.sum_mem (fun r _ ↦ A.mul_mem (A.prod_mem fun j _ ↦ ?_)
    (A.algebraMap_mem _)),?_⟩
  · exact A.pow_mem (Algebra.subset_adjoin ⟨j,rfl⟩) _
  intro x
  change B (fun _ ↦ ∑ i, x i.1 • e i) = _
  unfold P
  rw [B.map_sum (fun _ i ↦ x i.1 • e i),Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [B.map_smul_univ (fun i ↦ x (r i).1) (fun i ↦ e (r i)),
    Pi.mul_apply,Finset.prod_apply,smul_eq_mul]
  simp only [Pi.pow_apply]
  change (∏ i, x (r i).1) * B (e ∘ r) =
    (∏ j, (x j ^ 2) ^ pairedCount r j false) * B (e ∘ r)
  by_cases hb : B (e ∘ r) = 0
  · rw [hb,mul_zero,mul_zero]
  refine congrArg (· * B (e ∘ r)) (paired_product x r fun j ↦ pairedCount_eq r j ?_)
  obtain ⟨X,hX,hj⟩ := he j
  exact (mul_eq_zero.mp (hX.weight_sum (e ∘ r) (fun i ↦ pairedWeight j (r i))
    (fun i ↦ hj (r i)))).resolve_right hb

end ABPTV

end ClassicalFPP

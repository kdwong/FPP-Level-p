import ClassicalFPP.PowerSumGeneration
import Mathlib.Algebra.MvPolynomial.Funext

/-! Symmetric polynomial functions of the diagonal coordinates. -/
noncomputable section
open scoped Classical
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 510000
namespace ClassicalFPP.PowerSums
variable {ι : Type} [Fintype ι]

def power (d : ℕ) (x : ι → ℂ) : ℂ := ∑ i, x i ^ d

variable (ι) in
def realize : MvPolynomial ι ℂ →ₐ[ℂ] ((ι → ℂ) → ℂ) :=
  aeval (fun i : ι ↦ fun x : ι → ℂ ↦ x i)

theorem realize_apply (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    realize ι p x = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [realize]
  | add p q hp hq => simp only [map_add,Pi.add_apply,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,Pi.mul_apply,hp,map_mul,eval_X]
    simp only [realize,aeval_X]

theorem realize_psum (d : ℕ) :
    realize ι (psum ι ℂ d) = power d := by
  funext x
  simp [realize_apply,psum,power]

theorem eval_mem {p : MvPolynomial ι ℂ} (hp : IsSymmetric p) :
    (fun x : ι → ℂ ↦ eval x p) ∈ Algebra.adjoin ℂ (Set.range (power (ι := ι))) := by
  let A := Algebra.adjoin ℂ (Set.range (power (ι := ι)))
  have h (d : ℕ) : psum ι ℂ d ∈ A.comap (realize ι) := by
    change realize ι (psum ι ℂ d) ∈ A
    rw [realize_psum]
    exact Algebra.subset_adjoin (Set.mem_range_self d)
  have hm : realize ι p ∈ A := symmetric_mem (A.comap (realize ι)) h hp
  exact (show realize ι p = (fun x ↦ eval x p) from funext (realize_apply p)) ▸ hm

theorem mem_adjoin {f : (ι → ℂ) → ℂ}
    (hf : f ∈ Algebra.adjoin ℂ (Set.range (fun i : ι ↦ fun x : ι → ℂ ↦ x i)))
    (hs : ∀ (σ : Equiv.Perm ι) (x : ι → ℂ), f (x ∘ σ) = f x) :
    f ∈ Algebra.adjoin ℂ (Set.range (power (ι := ι))) := by
  have hle : Algebra.adjoin ℂ (Set.range (fun i : ι ↦ fun x : ι → ℂ ↦ x i)) ≤
      (realize ι).range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨X i,aeval_X _ _⟩
  obtain ⟨p,rfl⟩ := hle hf
  have hp : IsSymmetric p := by
    intro σ
    apply MvPolynomial.funext
    intro x
    rw [eval_rename]
    exact (realize_apply p (x ∘ σ)).symm.trans ((hs σ x).trans (realize_apply p x))
  exact (show (fun x ↦ eval x p) = realize ι p from (funext (realize_apply p)).symm) ▸ eval_mem hp

end ClassicalFPP.PowerSums

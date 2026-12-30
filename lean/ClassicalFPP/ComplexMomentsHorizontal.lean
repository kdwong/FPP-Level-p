import ClassicalFPP.ComplexMomentsKernel

/-! The horizontal derivatives and the dual circle action. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ComplexMoments
open SphericalMoments

variable {B : Type*} [CommRing B] [Algebra ℂ B] {ι : Type*} [Fintype ι]
variable (z w : B) (T : Derivation ℂ B B) (E F : ι → Derivation ℂ B B)

/-- The two scalar coordinates and their derivatives on the complex
unit sphere of real dimension $2a+1$. Here $a$ is the number of
complex directions transverse to the distinguished coordinate. -/
structure Coordinates (a : ℝ) : Prop where
  first : T z = z - 1
  second : T w = 1 - w
  upper : ∀ i, E i w = 0
  lower : ∀ i, F i z = 0
  mixed : ∑ i, E i z * F i w = z*w - z - w
  diagonal : ∑ i, E i (F i w) = (a:ℂ) • (w-1)

variable {z w T E F} {a : ℝ}

private theorem diagonal_term (z w : B) (a : ℝ) (m n : ℕ) :
    n • (kernel z w m (n-1) * ((a:ℂ) • (w-1))) =
      ((n:ℂ)*a) • (kernel z w m n - kernel z w m (n-1)) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,mul_smul_comm,mul_smul,Nat.cast_smul_eq_nsmul,kernel,kernel,pow_succ]
    congr 2
    ring

private theorem mixed_term (z w : B) (m n : ℕ) :
    n • (m • (kernel z w (m-1) (n-1) * (z*w-z-w))) =
      ((n:ℂ)*m) • (kernel z w m n - kernel z w m (n-1) - kernel z w (m-1) n) := by
  rw [mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
  cases m with
  | zero => simp
  | succ m =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one,kernel,pow_succ]
      congr 2
      ring

theorem Coordinates.horizontal (h : Coordinates z w T E F a) (m n : ℕ) :
    ∑ i, E i (F i (kernel z w m n)) =
      ((n:ℂ)*a) • (kernel z w m n - kernel z w m (n-1)) +
      ((n:ℂ)*m) • (kernel z w m n - kernel z w m (n-1) - kernel z w (m-1) n) := by
  simp only [fun i ↦ horizontal_kernel z w (E i) (F i) (h.upper i) (h.lower i),
    ← Finset.smul_sum,Finset.sum_add_distrib,← Finset.mul_sum,h.diagonal,h.mixed]
  rw [smul_add,diagonal_term,mixed_term]

end ClassicalFPP.ComplexMoments

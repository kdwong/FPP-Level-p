import ClassicalFPP.SphericalMomentsWeights
import Mathlib.Tactic.Module

/-! The infinitesimal actions on a product of powers. -/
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

/-- The polynomial kernel at integral exponents. The variables $z,w$
are one minus the two dual matrix coefficients. -/
def kernel (z w : B) (m n : ℕ) : B := z^m * w^n

variable (z w : B) (T : Derivation ℂ B B)

theorem circle_kernel (hz : T z = z-1) (hw : T w = 1-w) (m n : ℕ) :
    T (kernel z w m n) =
      (m:ℂ) • (kernel z w m n - kernel z w (m-1) n) +
      (n:ℂ) • (kernel z w m (n-1) - kernel z w m n) := by
  unfold kernel
  rw [T.leibniz,T.leibniz_pow,T.leibniz_pow,hz,hw]
  simp only [Nat.cast_smul_eq_nsmul,smul_eq_mul,nsmul_eq_mul]
  cases m <;> cases n <;> simp only [Nat.succ_sub_one,pow_succ,Nat.cast_zero] <;> ring

variable (E F : Derivation ℂ B B)

theorem holomorphic_kernel (hw : E w = 0) (m n : ℕ) :
    E (kernel z w m n) = m • (kernel z w (m-1) n * E z) := by
  rw [kernel,E.leibniz,E.leibniz_pow,E.leibniz_pow,hw,kernel]
  simp only [smul_eq_mul,nsmul_eq_mul]
  ring

theorem antiholomorphic_kernel (hz : F z = 0) (m n : ℕ) :
    F (kernel z w m n) = n • (kernel z w m (n-1) * F w) := by
  rw [kernel,F.leibniz,F.leibniz_pow,F.leibniz_pow,hz,kernel]
  simp only [smul_eq_mul,nsmul_eq_mul]
  ring

theorem horizontal_kernel (he : E w = 0) (hf : F z = 0) (m n : ℕ) :
    E (F (kernel z w m n)) = n • (kernel z w m (n-1) * E (F w) +
      m • (kernel z w (m-1) (n-1) * (E z * F w))) := by
  rw [antiholomorphic_kernel z w F hf,map_nsmul,E.leibniz,holomorphic_kernel z w E he]
  simp only [smul_eq_mul,nsmul_eq_mul]
  ring

end ClassicalFPP.ComplexMoments

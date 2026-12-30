import ClassicalFPP.ComplexMomentsRecurrence
import ClassicalFPP.SphericalMomentsEigen

/-! Bidegree of a first nonvanishing coefficient. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ComplexMoments
open SphericalMoments

variable {a : ℝ} {x y : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {P T : Module.End ℂ V} {u : ℕ → ℕ → V}

private theorem scale_ne (ha : 0 ≤ a) {m n : ℕ} (h : m ≠ 0 ∨ n ≠ 0) :
    (m:ℂ) + a + n ≠ 0 := by
  have hm : 0 < (m:ℝ) + a + n := by
    rcases h with h|h
    · have hp := Nat.pos_of_ne_zero h
      positivity
    have hp := Nat.pos_of_ne_zero h
    positivity
  exact_mod_cast hm.ne'

theorem Recurs.bidegree (hu : Recurs a P T u) (ha : 0 ≤ a) (m n : ℕ)
    (hz : ∀ i j, i+j < m+n → u i j = 0) :
    T (u m n) = ((n:ℂ)-m) • u m n ∧ P (u m n) = ((n:ℂ)*(a+m)) • u m n := by
  have h₁ : P (u m n) + (n:ℂ) • T (u m n) =
      ((n:ℂ)*(n+a)) • u m n := by
    rw [hu.right]
    by_cases h : n = 0
    · simp [h]
    rw [hz m (n-1) (by omega),sub_zero]
  have h₂ : P (u m n) - ((m:ℂ)+a) • T (u m n) =
      ((m:ℂ)*(m+a)) • u m n := by
    rw [hu.left]
    by_cases h : m = 0
    · simp [h]
    rw [hz (m-1) n (by omega),sub_zero]
  have ht : T (u m n) = ((n:ℂ)-m) • u m n := by
    by_cases h : m ≠ 0 ∨ n ≠ 0
    · apply smul_right_injective V (scale_ne ha h)
      change ((m:ℂ)+a+n) • T (u m n) = ((m:ℂ)+a+n) • (((n:ℂ)-m) • u m n)
      calc
        _ = (P (u m n) + (n:ℂ) • T (u m n)) -
            (P (u m n) - ((m:ℂ)+a) • T (u m n)) := by module
        _ = _ := by rw [h₁,h₂]; module
    push Not at h
    rw [h.1,h.2,sub_self,zero_smul,hu.base]
  refine ⟨ht,?_⟩
  rw [ht] at h₁
  rw [eq_sub_of_add_eq h₁]
  module

/-- The ordinary spherical Laplacian expressed in terms of the
circle derivative and the horizontal operator. -/
def laplace (a : ℝ) (P T : Module.End ℂ V) : Module.End ℂ V :=
  (4:ℂ) • P + T.comp T - (2*(a:ℂ)) • T

theorem Recurs.laplace_at_first (hu : Recurs a P T u) (ha : 0 ≤ a) (m n : ℕ)
    (hz : ∀ i j, i+j < m+n → u i j = 0) :
    laplace a P T (u m n) = eigen (2*a+1) (m+n) • u m n := by
  obtain ⟨ht,hp⟩ := hu.bidegree ha m n hz
  change (4:ℂ) • P (u m n) + T (T (u m n)) - (2*(a:ℂ)) • T (u m n) = _
  rw [hp,ht,map_smul,ht]
  simp only [eigen,Nat.cast_add,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_one]
  module

end ClassicalFPP.ComplexMoments

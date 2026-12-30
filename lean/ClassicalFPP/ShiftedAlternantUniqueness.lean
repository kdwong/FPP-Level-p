import ClassicalFPP.ShiftedAlternantMinimum

/-! Uniqueness of the polynomial of least degree, up to a scalar. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2100

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "Poly" => MvPolynomial I ℂ

variable {b : Bool} {a c : ℂ} {F G : MvPolynomial (Fin (n+1)) ℂ}

theorem Equations.linear (h : Equations b a c F) (k : Equations b a c G)
    (u v : ℂ) : Equations b a c (C u * F - C v * G) := by
  constructor
  · intro i
    rw [map_sub,map_mul,map_mul,rename_C,rename_C]
    linear_combination (C u) * h.exchanges i - (C v) * k.exchanges i
  intro hb
  have he (x : ℂ) : signChange (Fin.last n) (C x) = C x := bind₁_C_right _ _
  rw [map_sub,map_mul,map_mul,he,he]
  linear_combination (C u) * h.terminal hb - (C v) * k.terminal hb

/-- Any two solutions of degree at most the size of the staircase
are proportional. The formula holds even when one solution vanishes. -/
theorem Equations.proportional (h : Equations b a c F) (k : Equations b a c G)
    (hf : F.totalDegree ≤ size (staircase n b)) (hg : G.totalDegree ≤ size (staircase n b)) :
    C (coeff (staircase n b) G) * F = C (coeff (staircase n b) F) * G := by
  let u := coeff (staircase n b) G
  let v := coeff (staircase n b) F
  have hd : (C u * F - C v * G).totalDegree ≤ size (staircase n b) := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by simpa using hf)
    exact (totalDegree_mul _ _).trans (by simpa using hg)
  apply sub_eq_zero.mp
  by_contra he
  apply (h.linear k u v).staircase_coeff hd he
  rw [coeff_sub,coeff_C_mul,coeff_C_mul]
  exact sub_eq_zero.mpr (mul_comm u v)

theorem Equations.eval_ne_zero (h : Equations b a c F) (k : Equations b a c G)
    (hf : F.totalDegree ≤ size (staircase n b)) (hg : G.totalDegree ≤ size (staircase n b))
    (hn : F ≠ 0) {x : I → ℂ} (hx : eval x G ≠ 0) : eval x F ≠ 0 := by
  intro he
  have hu := congrArg (eval x) (h.proportional k hf hg)
  rw [map_mul,map_mul,eval_C,eval_C,he,mul_zero] at hu
  exact (mul_ne_zero (h.staircase_coeff hf hn) hx) hu.symm

/-- Reflection equations on the real locus suffice. -/
theorem equations_of_real
    (hs : ∀ i : Fin n, ∀ x : I → ℝ,
      (a + ((x i.castSucc : ℂ) - x i.succ)) *
        eval (fun k ↦ (x (Equiv.swap i.castSucc i.succ k) : ℂ)) F =
      (a - ((x i.castSucc : ℂ) - x i.succ)) * eval (fun k ↦ (x k : ℂ)) F)
    (ht : b = true → ∀ x : I → ℝ,
      (c + x (Fin.last n)) * eval (fun k ↦ Complex.ofReal (reflect (Fin.last n) x k)) F =
      (c - x (Fin.last n)) * eval (fun k ↦ (x k : ℂ)) F) :
    Equations b a c F := by
  constructor
  · intro i
    apply ext_real
    intro x
    simp only [map_mul,map_add,map_sub,eval_C,eval_X,eval_rename]
    exact hs i x
  intro hb
  apply ext_real
  intro x
  have he : reflect (Fin.last n) (fun i ↦ (x i : ℂ)) =
      fun i ↦ Complex.ofReal (reflect (Fin.last n) x i) := by
    funext i
    by_cases hi : i = Fin.last n <;> simp [reflect,hi]
  simp only [map_mul,map_add,map_sub,eval_C,eval_X,eval_signChange,he]
  exact ht hb x

end ClassicalFPP.ShiftedAlternant

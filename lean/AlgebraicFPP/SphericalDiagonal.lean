import AlgebraicFPP.DiagonalTrace

/-! Diagonal entries of the traceless self-adjoint compact representation. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ClassicalFPP.SectionNine
variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
local notation "I" => Fin (n+1)

variable (a : W →ₗ[ℂ] (Fin (n+1) → ℂ))

/-- Pair a traceless diagonal with the diagonal entries of a matrix. -/
def traceFunctional (v : Diagonal n) : Module.Dual ℂ W where
  toFun w := ∑ i, (v.val i : ℂ) * a w i
  map_add' x y := by simp only [map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem traceFunctional_apply (v : Diagonal n) (w : W) :
    traceFunctional a v w = ∑ i, (v.val i : ℂ) * a w i := rfl

/-- A projected matrix unit evaluates the corresponding diagonal entry. -/
theorem traceFunctional_unit (ha : ∀ w, ∑ j, a w j = 0) (i : I) (w : W) :
    traceFunctional a (diagonalUnit i) w = a w i := by
  rw [traceFunctional_apply]
  let t := (∑ j, (Pi.single i (1 : ℝ) : I → ℝ) j) / (n+1 : ℝ)
  have he (j : I) : (diagonalUnit i).val j =
      (Pi.single i (1 : ℝ) : I → ℝ) j - t := rfl
  simp only [he,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
    ha,mul_zero,sub_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply,hj]
  · simp

/-- Restriction to real diagonal matrices detects every nonzero trace
functional. -/
theorem traceFunctional_ne_zero
    (hd : ∀ v : Diagonal n, ∃ w, ∀ j, a w j = (v.val j : ℂ))
    (v : Diagonal n) (hv : v ≠ 0) : traceFunctional a v ≠ 0 := by
  obtain ⟨w,hw⟩ := hd v
  have hs : traceFunctional a v w = (traceForm n v v : ℂ) := by
    change ∑ i, (v.val i : ℂ) * a w i = ((∑ i, v.val i * v.val i : ℝ) : ℂ)
    simp only [hw,Complex.ofReal_sum,Complex.ofReal_mul]
  intro h
  rw [h,LinearMap.zero_apply] at hs
  have hn : (traceForm n v v : ℂ) ≠ 0 := by exact_mod_cast (traceForm_pos v hv).ne'
  exact hn hs.symm

theorem traceFunctional_fixed (v : Diagonal n) (x y : W) (h : a x = a y) :
    traceFunctional a v x = traceFunctional a v y := by
  rw [traceFunctional_apply,traceFunctional_apply,h]

end ClassicalFPP.SectionNine

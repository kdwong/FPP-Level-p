import AlgebraicFPP.FiniteExponential

/-! The one-parameter law for a family given coefficientwise by
an exponential series. No topology on the representation is needed. -/
noncomputable section
open Module NormedSpace
open scoped Nat
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.DerivationSeries

private theorem complex_exp_coefficients {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (T : W →L[ℂ] W) (l : W →L[ℂ] ℂ) (x : W) (t : ℝ) :
    HasSum (fun n : ℕ ↦ ((t^n / n ! : ℝ) : ℂ) * l ((T ^ n) x))
      (l (exp ((t : ℂ) • T) x)) := by
  let E := l.comp (ContinuousLinearMap.apply ℂ W x)
  have h := (exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • T)).map E E.continuous
  simp only [Function.comp_def,map_smul,smul_pow,smul_eq_mul] at h
  convert h using 1
  · funext n
    change _ = (n ! : ℂ)⁻¹ * ((t : ℂ)^n * l ((T ^ n) x))
    push_cast
    ring
  · rfl

theorem linear_group_of_series {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : End ℂ V) (A : ℝ → End ℂ V)
    (h : ∀ t v (l : Dual ℂ V),
      HasSum (fun n : ℕ ↦ ((t^n / n ! : ℝ) : ℂ) * l ((T ^ n) v)) (l (A t v))) (t u : ℝ) :
    A (t + u) = A t * A u := by
  let W := Fin (finrank ℂ V) → ℂ
  let e : V ≃ₗ[ℂ] W := (finBasis ℂ V).equivFun
  letI : NormedAlgebra ℚ (W →L[ℂ] W) := NormedAlgebra.restrictScalars ℚ ℂ _
  let B : W →L[ℂ] W := LinearMap.toContinuousLinearMap (e.conj T)
  have hB (n : ℕ) (v : V) : (B ^ n) (e v) = e ((T ^ n) v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' B,pow_succ' T]
      change B ((B ^ n) (e v)) = e (T ((T ^ n) v))
      rw [ih]
      change e (T (e.symm (e ((T ^ n) v)))) = _
      rw [e.symm_apply_apply]
  have he (s : ℝ) (v : V) : e (A s v) = exp ((s : ℂ) • B) (e v) := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    rw [map_sub,sub_eq_zero]
    have hs := complex_exp_coefficients B l.toContinuousLinearMap (e v) s
    simp only [hB] at hs
    exact (h s v (l.comp e.toLinearMap)).unique hs
  have hcomm : Commute ((t : ℂ) • B) ((u : ℂ) • B) := by
    change ((t : ℂ) • B) * ((u : ℂ) • B) = ((u : ℂ) • B) * ((t : ℂ) • B)
    apply ContinuousLinearMap.ext
    intro x
    change (t : ℂ) • B ((u : ℂ) • B x) = (u : ℂ) • B ((t : ℂ) • B x)
    rw [map_smul,map_smul,smul_comm]
  have hadd : ((t : ℂ) + (u : ℂ)) • B = (t : ℂ) • B + (u : ℂ) • B := by
    apply ContinuousLinearMap.ext
    intro x
    exact add_smul (t : ℂ) (u : ℂ) (B x)
  apply LinearMap.ext
  intro v
  apply e.injective
  rw [End.mul_apply,he,he,he,Complex.ofReal_add,hadd,exp_add_of_commute hcomm]
  rfl

end ClassicalFPP.DerivationSeries

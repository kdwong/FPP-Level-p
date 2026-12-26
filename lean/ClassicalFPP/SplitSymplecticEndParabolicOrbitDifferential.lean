import ClassicalFPP.SplitSymplecticEndLeviOrbitDifferential
import ClassicalFPP.SplitSymplecticEndRealLeviMatrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Differentiation of the original normalized inducing action along an
arbitrary differentiable curve through the identity of the real parabolic. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups
open scoped Topology
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

private theorem realEnd_signedScalar_hasDerivAt
    (m : ℕ) (q : ℂ) (a : ℝ → ℝ) (b : ℝ)
    (a₀ : a 0 = 1) (ha : HasDerivAt a b 0) :
    HasDerivAt (fun t : ℝ ↦
      (SignType.sign (a t) : ℂ) ^ m *
        Complex.exp (q * (Real.log (a t) : ℂ)))
      ((b : ℂ) * q) 0 := by
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (a t)) b 0 := by
    have hd := (Real.hasDerivAt_log (by simpa [a₀] : a 0 ≠ 0)).comp 0 ha
    simpa only [a₀, inv_one, one_mul, Function.comp_def] using hd
  have hexp : HasDerivAt
      (fun t : ℝ ↦ Complex.exp ((Real.log (a t)) • q))
      ((b : ℂ) * q) 0 := by
    have hd := (hasDerivAt_exp_smul_const q (Real.log (a 0))).scomp 0 hlog
    simpa only [Function.comp_def, ← Complex.exp_eq_exp_ℂ, Complex.real_smul,
      a₀, Real.log_one, zero_smul, Complex.exp_zero, one_mul] using hd
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < a t :=
    ha.continuousAt.eventually (eventually_gt_nhds (by simpa [a₀]))
  have heq :
      (fun t : ℝ ↦ (SignType.sign (a t) : ℂ) ^ m *
        Complex.exp (q * (Real.log (a t) : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ Complex.exp ((Real.log (a t)) • q)) := by
    filter_upwards [hpos] with t ht
    rw [sign_pos ht]
    simp only [SignType.coe_one, one_pow, one_mul]
    congr 1
    change q * (Real.log (a t) : ℂ) = (Real.log (a t) : ℂ) * q
    ring
  exact hexp.congr_of_eventuallyEq heq

variable (m : ℕ)
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

/-- For an arbitrary differentiable curve through the identity in the
original real-line parabolic, the differential of normalized induction is
the active-line derivative times `x + m + 1`, plus the complementary
symplectic orbit derivative. -/
theorem realEndOriginalNormalizedInducing_hasDerivAt
    (ρ : Representation ℂ (symplecticGroup (Fin m) ℝ) H)
    (x : ℂ)
    (p : ℝ → realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (v d : H) (b : ℝ)
    (p₀ : p 0 = 1)
    (hb : HasDerivAt
      (fun t : ℝ ↦ realLineScalar (m + 1) (0 : Fin (m + 1)) (p t)) b 0)
    (hd : HasDerivAt (fun t : ℝ ↦ ρ (realLeviLowerGroupHom m (p t)) v) d 0) :
    HasDerivAt (fun t : ℝ ↦ realEndOriginalNormalizedInducing m ρ x (p t) v)
      (((b : ℂ) * (x + (m + 1 : ℕ))) • v + d) 0 := by
  let a : ℝ → ℝ := fun t ↦ realLineScalar (m + 1) (0 : Fin (m + 1)) (p t)
  let q : ℂ := x + (m + 1 : ℕ)
  let c : ℝ → ℂ := fun t ↦
    (SignType.sign (a t) : ℂ) ^ m * Complex.exp (q * (Real.log (a t) : ℂ))
  have a₀ : a 0 = 1 := by simp [a, p₀, realLineScalar_one]
  have hc : HasDerivAt c ((b : ℂ) * q) 0 :=
    realEnd_signedScalar_hasDerivAt m q a b a₀ hb
  have he : (fun t : ℝ ↦ realEndOriginalNormalizedInducing m ρ x (p t) v) =
      (fun t : ℝ ↦ c t • ρ (realLeviLowerGroupHom m (p t)) v) := by
    funext t
    exact realEndOriginalNormalizedInducing_scalar m ρ x (p t) v
  rw [he]
  have hfun : (c • (fun t : ℝ ↦ ρ (realLeviLowerGroupHom m (p t)) v)) =
      (fun t : ℝ ↦ c t • ρ (realLeviLowerGroupHom m (p t)) v) := by
    funext t
    rfl
  have hprod := hc.smul hd
  rw [hfun] at hprod
  simpa [c, q, a₀, p₀, sign_one, add_comm] using hprod

/-- In the original matrix coordinates, the active-line derivative is the
distinguished diagonal entry of the ambient matrix derivative. -/
theorem realEndOriginalNormalizedInducing_hasDerivAt_of_matrix
    (ρ : Representation ℂ (symplecticGroup (Fin m) ℝ) H)
    (x : ℂ)
    (p : ℝ → realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (v d : H)
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (p₀ : p 0 = 1)
    (hY : ∀ i j, HasDerivAt (fun t : ℝ ↦ (p t).val.val i j) (Y i j) 0)
    (hd : HasDerivAt (fun t : ℝ ↦ ρ (realLeviLowerGroupHom m (p t)) v) d 0) :
    HasDerivAt (fun t : ℝ ↦ realEndOriginalNormalizedInducing m ρ x (p t) v)
      (((Y (Sum.inl 0) (Sum.inl 0) : ℂ) * (x + (m + 1 : ℕ))) • v + d) 0 :=
  realEndOriginalNormalizedInducing_hasDerivAt m ρ x p v d
    (Y (Sum.inl 0) (Sum.inl 0)) p₀
    (realLineScalar_hasDerivAt_of_entries m p Y hY) hd

end ClassicalFPP.SplitSymplecticEnd

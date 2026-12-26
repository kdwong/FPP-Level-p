import ClassicalFPP.SplitSymplecticEndRealLeviInducingSection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiation of the original inducing action along the positive
active-line factor of its actual Levi subgroup. -/

noncomputable section

open Matrix Representation
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

/-- The positive active-line one-parameter subgroup, expressed as a real unit. -/
def realEndPositiveLineUnit (t : ℝ) : ℝˣ :=
  Units.mk0 (Real.exp t) (Real.exp_ne_zero t)

variable (m : ℕ)
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

/-- Along a positive active-line curve and an arbitrary curve in the
complementary symplectic group, the original inducing action is the
exponential scalar factor times the complementary group action. -/
theorem realEndOriginalNormalizedInducing_positiveLine_curve
    (ρ : Representation ℂ (symplecticGroup (Fin m) ℝ) H)
    (x : ℂ) (a : ℝ) (h : ℝ → symplecticGroup (Fin m) ℝ) (v : H) (t : ℝ) :
    realEndOriginalNormalizedInducing m ρ x
      (realLeviBlockParabolic m (realEndPositiveLineUnit (a * t)) (h t)) v =
        Complex.exp (t • ((a : ℂ) * (x + (m + 1 : ℕ)))) • ρ (h t) v := by
  have he := realEndOriginalNormalizedInducing_section m ρ x
    (realEndPositiveLineUnit (a * t)) (h t) v
  change realEndOriginalNormalizedInducing m ρ x
    (realLeviBlockParabolic m (realEndPositiveLineUnit (a * t)) (h t)) v = _ at he
  rw [he]
  have hs : SignType.sign ((realEndPositiveLineUnit (a * t) : ℝˣ) : ℝ) = 1 := by
    simpa [realEndPositiveLineUnit] using sign_pos (Real.exp_pos (a * t))
  have hl : Real.log ((realEndPositiveLineUnit (a * t) : ℝˣ) : ℝ) = a * t := by
    exact Real.log_exp (a * t)
  rw [hs, hl]
  have harg : (x + (m + 1 : ℕ)) * ((a * t : ℝ) : ℂ) =
      t • ((a : ℂ) * (x + (m + 1 : ℕ))) := by
    change (x + (m + 1 : ℕ)) * ((a * t : ℝ) : ℂ) =
      (t : ℂ) * ((a : ℂ) * (x + (m + 1 : ℕ)))
    push_cast
    ring
  simpa only [SignType.coe_one, one_pow, one_mul, harg]

/-- The differential of the actual inducing action along a Levi curve.
The derivative of the complementary orbit is supplied explicitly. -/
theorem realEndOriginalNormalizedInducing_positiveLine_hasDerivAt
    (ρ : Representation ℂ (symplecticGroup (Fin m) ℝ) H)
    (x : ℂ) (a : ℝ) (h : ℝ → symplecticGroup (Fin m) ℝ) (v d : H)
    (h₀ : h 0 = 1)
    (hd : HasDerivAt (fun t : ℝ ↦ ρ (h t) v) d 0) :
    HasDerivAt (fun t : ℝ ↦ realEndOriginalNormalizedInducing m ρ x
      (realLeviBlockParabolic m (realEndPositiveLineUnit (a * t)) (h t)) v)
      (((a : ℂ) * (x + (m + 1 : ℕ))) • v + d) 0 := by
  have he : (fun t : ℝ ↦ realEndOriginalNormalizedInducing m ρ x
      (realLeviBlockParabolic m (realEndPositiveLineUnit (a * t)) (h t)) v) =
      (fun t : ℝ ↦ Complex.exp (t • ((a : ℂ) * (x + (m + 1 : ℕ)))) • ρ (h t) v) := by
    funext t
    exact realEndOriginalNormalizedInducing_positiveLine_curve m ρ x a h v t
  rw [he]
  have hs : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (t • ((a : ℂ) * (x + (m + 1 : ℕ)))))
      ((a : ℂ) * (x + (m + 1 : ℕ))) 0 := by
    simpa only [← Complex.exp_eq_exp_ℂ, zero_smul, Complex.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const ((a : ℂ) * (x + (m + 1 : ℕ))) (0 : ℝ)
  have hprod := hs.smul hd
  have hfun :
      ((fun t : ℝ ↦ Complex.exp (t • ((a : ℂ) * (x + (m + 1 : ℕ))))) •
        (fun t : ℝ ↦ ρ (h t) v)) =
      (fun t : ℝ ↦ Complex.exp (t • ((a : ℂ) * (x + (m + 1 : ℕ)))) • ρ (h t) v) := by
    funext t
    rfl
  rw [hfun] at hprod
  simpa [h₀, add_comm] using hprod

/-- The same differential applies to any curve in the actual real-line
parabolic whose active-line character is the positive exponential curve.
Only the derivative of the complementary group orbit is required. -/
theorem realEndOriginalNormalizedInducing_parabolicCurve_hasDerivAt
    (ρ : Representation ℂ (symplecticGroup (Fin m) ℝ) H)
    (x : ℂ) (a : ℝ)
    (p : ℝ → realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (v d : H)
    (ha : ∀ t : ℝ,
      realLineCharacter (m + 1) (0 : Fin (m + 1)) (p t) = realEndPositiveLineUnit (a * t))
    (h₀ : realLeviLowerGroupHom m (p 0) = 1)
    (hd : HasDerivAt (fun t : ℝ ↦ ρ (realLeviLowerGroupHom m (p t)) v) d 0) :
    HasDerivAt (fun t : ℝ ↦ realEndOriginalNormalizedInducing m ρ x (p t) v)
      (((a : ℂ) * (x + (m + 1 : ℕ))) • v + d) 0 := by
  let h : ℝ → symplecticGroup (Fin m) ℝ :=
    fun t ↦ realLeviLowerGroupHom m (p t)
  have he : (fun t : ℝ ↦ realEndOriginalNormalizedInducing m ρ x (p t) v) =
      (fun t : ℝ ↦ realEndOriginalNormalizedInducing m ρ x
        (realLeviBlockParabolic m (realEndPositiveLineUnit (a * t)) (h t)) v) := by
    funext t
    have hp : realLineLeviProjection m (p t) =
        realLineLeviProjection m
          (realLeviBlockParabolic m (realEndPositiveLineUnit (a * t)) (h t)) := by
      rw [realLineLeviProjection_blockParabolic]
      exact Prod.ext (ha t) rfl
    rw [realEndOriginalNormalizedInducing_eq_Levi_comp]
    exact congrArg (fun q ↦ realEndLeviRepresentation m ρ x q v) hp
  rw [he]
  exact realEndOriginalNormalizedInducing_positiveLine_hasDerivAt m ρ x a h v d h₀ hd

end ClassicalFPP.SplitSymplecticEnd

import SharedGK.Modules.Basic
import AlgebraicFPP.SpinSlopeOrder
import ClassicalFPP.SectionSevenCentral

/-! The common determinant on the Levi of the constant crossings. -/

noncomputable section
open Module MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2300

namespace ClassicalFPP.SectionSeven.SignedOrder
open ClassicalFPP.SectionFour

variable {c : ℕ}
local notation "Idx" => Fin c ⊕ Fin c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

def signedVector : Idx → Fin c → ℂ
  | .inl i => Pi.single i 1
  | .inr i => -Pi.single i 1

/-- Logarithmic coordinates of the split torus belonging to the
roots crossed between the two chambers. -/
def crossedSpan (a b : Grade c) : Submodule ℂ (Fin c → ℂ) :=
  Submodule.span ℂ {z | ∃ p q, Crosses a b p q ∧ z = signedVector q - signedVector p}

theorem exponent_slope (I : Finset (Fin c)) : exponent (slope I) = central I := by
  unfold exponent central
  conv_rhs => arg 1; rw [show I = Finset.univ.filter (· ∈ I) by ext; simp]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ I <;> simp [slope,hi]

theorem central_signed (I : Finset (Fin c)) (p : Idx) :
    central I (signedVector p) = (w (slope I) p : ℂ) := by
  have e (i : Fin c) : central I (Pi.single i 1) = (slope I i : ℂ) := by
    by_cases hi : i ∈ I <;>
      simp [central,LinearMap.sum_apply,LinearMap.proj_apply,Pi.single_apply,slope,hi]
  cases p <;> simp [signedVector,e]

theorem product_one {I : Finset (Fin c)} {a b : Grade c}
    (h : Respects (fun p q ↦ w (slope I) p = w (slope I) q) a b)
    (z : Fin c → ℝ) (hn : ∀ i, z i ≠ 0) (hz : logDet z ∈ crossedSpan a b) :
    ∏ i ∈ I, |z i| = 1 := by
  have hs : crossedSpan a b ≤ LinearMap.ker (central I) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,q,hc,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub,central_signed,central_signed,h p q hc,sub_self]
  have e := LinearMap.mem_ker.mp (hs hz)
  have hp (i) (_ : i ∈ I) : 0 < |z i| := abs_pos.mpr (hn i)
  simp only [central,LinearMap.sum_apply,LinearMap.proj_apply,logDet] at e
  rw [← Complex.ofReal_sum, ← Real.log_prod (fun i hi ↦ (hp i hi).ne'),
    Complex.ofReal_eq_zero] at e
  rw [← Real.exp_log (Finset.prod_pos hp), e,Real.exp_zero]

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- Integral presentation of matrix entries of an ordinary operator
along an affine line. The logarithmic torus term is in the span of
the crossed coroots. -/
structure CrossedIntegral (x u : Fin c → ℝ) (a b : Grade c) (B : Ray → M →ₗ[ℂ] N) where
  Ω : Type
  measurable : MeasurableSpace Ω
  measure : @Measure Ω measurable
  det : Ω → Fin c → ℝ
  nonzero : ∀ z i, det z i ≠ 0
  support : ∀ z, logDet (det z) ∈ crossedSpan a b
  ζ : Dual ℂ (Fin c → ℂ)
  parameter : ℂ
  family : ℂ → ℂ → M →ₗ[ℂ] N
  value : ∀ t, B t = family (t.val : ℂ) parameter
  kernel : Dual ℂ N → ℝ → M → Ω → ℂ
  integral : letI := measurable
    ∀ (φ : Dual ℂ N) (v : ℂ) (s : ℝ), 0 < s → ∀ m, φ (family v s m) =
      ∫ z, Complex.exp ((exponent x + (s : ℂ) • ζ + v • exponent u)
        (logDet (det z))) * kernel φ s m z ∂measure
  meromorphic : ∀ (φ : Dual ℂ N) v m, MeromorphicOn (fun s ↦ φ (family v s m)) Set.univ
  regular : ∀ (φ : Dual ℂ N) (t : Ray) m,
    ContinuousAt (fun s ↦ φ (family (t.val : ℂ) s m)) parameter

def CrossedIntegral.centralIntegral {x : Fin c → ℝ} {I : Finset (Fin c)}
    {a b : Grade c} {B : Ray → M →ₗ[ℂ] N}
    (T : CrossedIntegral x (slope I) a b B)
    (h : Respects (fun p q ↦ w (slope I) p = w (slope I) q) a b) :
    CentralIntegral x I B where
  Ω := T.Ω
  measurable := T.measurable
  measure := T.measure
  det := T.det
  derived z := product_one h (T.det z) (T.nonzero z) (T.support z)
  ζ := T.ζ
  parameter := T.parameter
  family := T.family
  value := T.value
  kernel := T.kernel
  integral := by simpa only [exponent_slope] using T.integral
  meromorphic := T.meromorphic
  regular := T.regular

end ClassicalFPP.SectionSeven.SignedOrder

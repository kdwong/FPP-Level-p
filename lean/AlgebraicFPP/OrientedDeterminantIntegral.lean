import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedCentralKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The central independence of the intermediate integral from determinant one on the derived factor. -/

noncomputable section
open Module MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 420000

namespace ClassicalFPP.SectionSix.IntegralDatum

variable (R : IntegralDatum) (I : Finset (Fin R.f))

theorem log_abs_mem_internalSpan (d : Fin R.f ⊕ Fin R.r → ℝ)
    (hd : ∀ i ∈ I, d (.inl i) ≠ 0)
    (hdet : ∏ i ∈ I, |d (.inl i)| = 1) :
    (fun j ↦ (Real.log |d j| : ℂ)) ∈ R.internalSpan I := by
  apply R.mem_internalSpan_of_sum I
  have hlog : ∑ i ∈ I, Real.log |d (.inl i)| = 0 := by
    rw [← Real.log_prod (fun i hi ↦ abs_ne_zero.mpr (hd i hi)), hdet, Real.log_one]
  exact_mod_cast hlog

variable {R I} {M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N]

/-- If the product of the absolute determinants of the moving blocks
is one, the integral on the derived factor is unchanged by a common
translation of their parameters. -/
def CentralIntegral.of_determinant_one
    {B : Set.Ici (0 : ℝ) → M →ₗ[ℂ] N}
    {Ω : Type} (mΩ : MeasurableSpace Ω) (ν : @Measure Ω mΩ)
    (d : Ω → (Fin R.f ⊕ Fin R.r) → ℝ)
    (hd : ∀ n i, i ∈ I → d n (.inl i) ≠ 0)
    (hdet : ∀ n, ∏ i ∈ I, |d n (.inl i)| = 1)
    (ζ : Dual ℂ R.SplitPoint) (p : ℂ) (family : ℂ → ℂ → M →ₗ[ℂ] N)
    (hv : ∀ t, B t = family (t.val : ℂ) p)
    (kernel : Dual ℂ N → ℝ → M → Ω → ℂ)
    (hf : letI := mΩ
      ∀ (φ : Dual ℂ N) (v : ℂ) (s : ℝ), 0 < s → ∀ m, φ (family v s m) =
      ∫ n, Complex.exp ((R.exponent I 0 + (s : ℂ) • ζ + v • R.direction I)
        (fun j ↦ (Real.log |d n j| : ℂ))) * kernel φ s m n ∂ν)
    (hm : ∀ (φ : Dual ℂ N) v m, MeromorphicOn (fun s ↦ φ (family v s m)) Set.univ)
    (hr : ∀ (φ : Dual ℂ N) (t : Set.Ici (0 : ℝ)) m,
      ContinuousAt (fun s ↦ φ (family (t.val : ℂ) s m)) p) :
    R.CentralIntegral I B where
  Ω := Ω
  measurable := mΩ
  measure := ν
  logarithm n j := (Real.log |d n j| : ℂ)
  internal n := R.log_abs_mem_internalSpan I (d n) (hd n) (hdet n)
  ζ := ζ
  parameter := p
  family := family
  value := hv
  kernel := kernel
  integral := hf
  meromorphic := hm
  regular := hr

end ClassicalFPP.SectionSix.IntegralDatum

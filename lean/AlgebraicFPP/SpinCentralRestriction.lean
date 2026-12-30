import ClassicalFPP.SectionSevenCentral

/-! Restriction of the central integral to a fixed compact summand. -/

noncomputable section
open Module
set_option autoImplicit false
set_option maxHeartbeats 360000

namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {x : Fin r → ℝ} {I : Finset (Fin r)}
  {L M N : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {B : Ray → M →ₗ[ℂ] N}

/-- Precomposition with an operator independent of the parameter changes
only the vector in the integrand. In particular the derived-group
condition and the domain of meromorphic continuation are unchanged. -/
def CentralIntegral.precomp (F : CentralIntegral x I B) (p : L →ₗ[ℂ] M) :
    CentralIntegral x I (fun t ↦ (B t).comp p) where
  Ω := F.Ω
  measurable := F.measurable
  measure := F.measure
  det := F.det
  derived := F.derived
  ζ := F.ζ
  parameter := F.parameter
  family v s := (F.family v s).comp p
  value t := congrArg (fun f : M →ₗ[ℂ] N ↦ f.comp p) (F.value t)
  kernel φ s m := F.kernel φ s (p m)
  integral := fun φ v s hs m ↦ F.integral φ v s hs (p m)
  meromorphic φ v m := F.meromorphic φ v (p m)
  regular φ t m := F.regular φ t (p m)

end ClassicalFPP.SectionSeven

import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixCentralIntegral

/-! Independence of the internal integral from the choice of bases
of the two compact multiplicity spaces. -/
noncomputable section
open Module MeasureTheory
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionSix.IntegralDatum
variable {R : IntegralDatum} {I : Finset (Fin R.f)}
  {M N M' N' : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup M'] [Module ℂ M'] [AddCommGroup N'] [Module ℂ N']

local notation "Ray" => Set.Ici (0 : ℝ)

/-- Precomposition and postcomposition by fixed linear maps preserve the
integral formula and the regular value of its meromorphic continuation. -/
def CentralIntegral.transform {B : Ray → M →ₗ[ℂ] N}
    (F : R.CentralIntegral I B) (a : M' →ₗ[ℂ] M) (b : N →ₗ[ℂ] N') :
    R.CentralIntegral I (fun t ↦ b.comp ((B t).comp a)) where
  Ω := F.Ω
  measurable := F.measurable
  measure := F.measure
  logarithm := F.logarithm
  internal := F.internal
  ζ := F.ζ
  parameter := F.parameter
  family v s := b.comp ((F.family v s).comp a)
  value t := congrArg (fun L : M →ₗ[ℂ] N ↦ b.comp (L.comp a)) (F.value t)
  kernel φ s m := F.kernel (φ.comp b) s (a m)
  integral := fun φ v s hs m ↦ F.integral (φ.comp b) v s hs (a m)
  meromorphic φ v m := F.meromorphic (φ.comp b) v (a m)
  regular φ t m := F.regular (φ.comp b) t (a m)

end ClassicalFPP.SectionSix.IntegralDatum

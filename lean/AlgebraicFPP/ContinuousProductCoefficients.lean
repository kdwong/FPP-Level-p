import SharedGK.Modules.Basic
import AlgebraicFPP.CompactAgreement

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes

variable {H K V W : Type} [Group H] [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ H V} {σ : Representation ℂ K W}

variable [TopologicalSpace H] [TopologicalSpace K]

theorem ContinuousCoefficients.on_left (K : Type) [Group K] [TopologicalSpace K]
    (h : ContinuousCoefficients ρ) :
    ContinuousCoefficients (ρ.comp (MonoidHom.fst H K)) :=
  h.comp _ continuous_fst

theorem ContinuousCoefficients.on_right (H : Type) [Group H] [TopologicalSpace H]
    (h : ContinuousCoefficients σ) :
    ContinuousCoefficients (σ.comp (MonoidHom.snd H K)) :=
  h.comp _ continuous_snd

/-- Matrix coefficients of the exterior tensor product are continuous
when the first representation is finite dimensional. -/
theorem ContinuousCoefficients.exterior [FiniteDimensional ℂ V]
    (h : ContinuousCoefficients ρ) (k : ContinuousCoefficients σ) :
    ContinuousCoefficients (Representation.tprod (ρ.comp (MonoidHom.fst H K)) (σ.comp (MonoidHom.snd H K))) :=
  (h.on_left K).tensor (k.on_right H)

end ClassicalFPP.SectionSeven.Axes

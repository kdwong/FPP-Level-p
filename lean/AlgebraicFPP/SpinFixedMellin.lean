import AlgebraicFPP.SpinCrossedIntegral

/-! The Mellin transform of the point mass at the identity.
This gives an integral representation of a constant family of linear maps. -/

noncomputable section
open Module MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 470000

namespace ClassicalFPP.SectionSeven.SignedOrder
open ClassicalFPP.SectionFour

variable {c : ℕ}
  {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- When the operator is already known to be constant, the representing
measure can be supported at the identity, whose logarithm belongs to the
span of the crossed coroots for any pair of chambers. -/
def CrossedIntegral.of_constant (x u : Fin c → ℝ) (a b : Grade c) (B : Ray → M →ₗ[ℂ] N)
    (L : M →ₗ[ℂ] N) (hL : ∀ t, B t = L) : CrossedIntegral x u a b B where
  Ω := Unit
  measurable := inferInstance
  measure := Measure.dirac ()
  det := fun _ _ ↦ 1
  nonzero := fun _ _ ↦ one_ne_zero
  support := by
    intro z
    rw [show logDet (fun _ : Fin c ↦ 1) = 0 by ext i; simp [logDet]]
    exact Submodule.zero_mem _
  ζ := 0
  parameter := 0
  family := fun _ _ ↦ L
  value := hL
  kernel := fun φ _ m _ ↦ φ (L m)
  integral := by
    intro φ v s hs m
    have h : logDet (fun _ : Fin c ↦ 1) = 0 := by ext i; simp [logDet]
    simp [h]
  meromorphic := fun _ _ _ _ _ ↦ analyticAt_const.meromorphicAt
  regular := fun _ _ _ ↦ continuousAt_const

end ClassicalFPP.SectionSeven.SignedOrder

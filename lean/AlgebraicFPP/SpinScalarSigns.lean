import AlgebraicFPP.CliffordSignEvaluation

/-! Restriction of the compact multiplicity space to the simultaneous
diagonal signs on the inducing line. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

open Representation

variable {H K A M Z : Type} [Group K] [Group H]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup Z] [Module ℂ Z]
    {α : Representation ℂ K A} {μ : Representation ℂ K M} {ρ : Representation ℂ K Z}
    {p : H →* K}

namespace Restriction

theorem paired_sign_fibre (C : Restriction α ρ)
    {B : Representation ℂ H X} (rows : Representation.Equiv (μ.dual.comp p) B)
    (g : Signs c → H) (χ : Signs c →* ℤˣ)
    {β : Representation ℂ (Signs c) X}
    (hg : ∀ s, B (g s) = β s)
    (hf : ∀ s u, C.ev (ρ (p (g s))⁻¹ u) = ((χ s).val : ℂ) • C.ev u)
    (f : Dual ℂ C.F) (hi : Function.Injective f) :
    ∃ S : SignFibre β (μ.IntertwiningMap ρ),
      ∀ m, S.coefficient m = 0 → ∀ l, C.fibre m l = 0 := by
  refine C.sign_fibre (fun s ↦ (p (g s))⁻¹) χ rows.toLinearEquiv.toLinearMap
    rows.toLinearEquiv.injective ?_ hf f hi
  intro s w
  rw [← hg]
  exact (rows.toIntertwiningMap.isIntertwining _ _ (g s) w).symm

theorem paired_sign_dimension (C : Restriction α ρ)
    {B : Representation ℂ H X} (rows : Representation.Equiv (μ.dual.comp p) B)
    (g : Signs c → H) (χ : Signs c →* ℤˣ)
    {β : Representation ℂ (Signs c) X} [FiniteDimensional ℂ X] (hβ : AxisSpin d β)
    (hg : ∀ s, B (g s) = β s)
    (hf : ∀ s u, C.ev (ρ (p (g s))⁻¹ u) = ((χ s).val : ℂ) • C.ev u)
    (f : Dual ℂ C.F) (hi : Function.Injective f)
    (m : μ.IntertwiningMap ρ) (hm : m ≠ 0) :
    finrank ℂ (μ.IntertwiningMap ρ) = 1 := by
  refine C.scalar_multiplicity hβ (fun s ↦ (p (g s))⁻¹) χ rows.toLinearEquiv.toLinearMap
    rows.toLinearEquiv.injective ?_ hf f hi m hm
  intro s w
  rw [← hg]
  exact (rows.toIntertwiningMap.isIntertwining _ _ (g s) w).symm

end Restriction
end ClassicalFPP.SectionSeven

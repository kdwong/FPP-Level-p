import AlgebraicFPP.SpinScalarCharacter

/-! The sign character is forced by lifts of the simultaneous signs
and a one-dimensional space of inducing vectors. -/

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

variable {V : Type} [AddCommGroup V] [Module ℂ V]

private theorem scalar_on_line (hV : finrank ℂ V = 1) (a : End ℂ V) :
    ∃ z : ℂ, ∀ v, a v = z • v := by
  letI : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by rw [hV]; norm_num)
  let e := LinearEquiv.ofFinrankEq V ℂ (hV.trans (Module.finrank_self ℂ).symm)
  refine ⟨e (a (e.symm 1)),fun v ↦ ?_⟩
  have he : e v • e.symm 1 = v := by rw [← map_smul, smul_eq_mul,mul_one,e.symm_apply_apply]
  apply e.injective
  conv => lhs; rw [← he]
  rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem signs_of_lifts (C : Restriction α ρ)
    {B : Representation ℂ H X} (rows : Representation.Equiv (μ.dual.comp p) B)
    (g : Signs c → H) (β : Representation ℂ (Signs c) X)
    (hg : ∀ s, B (g s) = β s)
    {ι : Type} (a : ι → End ℂ V) (hV : finrank ℂ V = 1)
    (L : Signs c → ι → Prop) (hL : ∀ s, ∃ b, L s b)
    (he : ∀ s b (z : ℂ), L s b → (∀ v, a b v = z • v) →
      ∀ u, C.ev (ρ (p (g s))⁻¹ u) = z • C.ev u)
    (m : μ.IntertwiningMap ρ) (hm : m ≠ 0) :
    ∃ η : Signs c →* ℤˣ, ∀ s, ∃ b, L s b ∧ ∀ v, a b v = ((η s).val : ℂ) • v := by
  choose b hb using hL
  choose z hz using fun s ↦ scalar_on_line hV (a (b s))
  obtain ⟨η,hη⟩ := C.paired_sign_character rows g β hg z
    (fun s ↦ he s _ _ (hb s) (hz s)) m hm
  exact ⟨η,fun s ↦ ⟨b s,hb s,fun v ↦ by rw [hη,hz]⟩⟩

end Restriction
end ClassicalFPP.SectionSeven

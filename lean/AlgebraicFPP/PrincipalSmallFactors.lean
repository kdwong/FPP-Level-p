import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalSignLines

/-! A simple module contained in the restriction to the full stabilizer
is a character, as soon as its action commutes with the paired signs. -/

noncomputable section
open scoped Classical
open Module Representation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 360000

namespace ClassicalFPP.SectionSeven.AxisSpin

variable {c d : ℕ} {W V U : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ W] {ρ : Representation ℂ (Signs c) W}

theorem character_of_restriction {I : Type*} (R : I → End ℂ U) (S : I → End ℂ V)
    (hS : ∀ M : Submodule ℂ V, (∀ i x, x ∈ M → S i x ∈ M) → M = ⊥ ∨ M = ⊤)
    (e : V →ₗ[ℂ] U) (hne : e ≠ 0) (he : ∀ i x, e (S i x) = R i (e x))
    (H : AxisSpin d ρ) (T : W ≃ₗ[ℂ] Dual ℂ U)
    (hc : ∀ i t, Commute (ρ t) (T.symm.conj (R i).dualMap)) :
    finrank ℂ V = 1 := by
  let L := e.dualMap.comp T.toLinearMap
  have h : ∃ w, L w ≠ 0 := by
    by_contra! hh
    apply hne
    apply LinearMap.ext
    intro v
    change e v = 0
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro f
    obtain ⟨w,rfl⟩ := T.surjective f
    exact LinearMap.congr_fun (hh w) v
  obtain ⟨χ,w,hw,ht⟩ := detect_signs ρ L h
  have hv : w ≠ 0 := fun h ↦ hw (h ▸ map_zero L)
  have hk : ∀ i x, x ∈ LinearMap.ker (L w) → S i x ∈ LinearMap.ker (L w) := by
    intro i x hx
    obtain ⟨z,hz⟩ := H.eigenline χ hv ht _ (hc i)
    have heq := congrArg T hz
    change T (z • w) = T (T.symm ((R i).dualMap (T w))) at heq
    rw [map_smul,T.apply_symm_apply] at heq
    change T w (e x) = 0 at hx
    change T w (e (S i x)) = 0
    rw [he]
    exact (LinearMap.congr_fun heq (e x)).symm.trans (by rw [LinearMap.smul_apply,hx,smul_zero])
  have hz := (hS _ hk).resolve_right (fun h ↦ hw (LinearMap.ker_eq_top.mp h))
  have hi := LinearMap.ker_eq_bot.mp hz
  let := FiniteDimensional.of_injective (L w) hi
  let : Nontrivial V := (not_subsingleton_iff_nontrivial.mp
    (fun h ↦ hw (LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0,map_zero,map_zero])))
  exact le_antisymm ((L w).finrank_le_finrank_of_injective hi |>.trans_eq (finrank_self ℂ))
    finrank_pos

#print axioms character_of_restriction
end ClassicalFPP.SectionSeven.AxisSpin

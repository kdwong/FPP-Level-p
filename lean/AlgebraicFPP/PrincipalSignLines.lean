import Mathlib.LinearAlgebra.Eigenspace.Basic
import SharedGK.Modules.Basic
import AlgebraicFPP.SpinScalarCharacter
import ClassicalFPP.SectionSevenSignFibre

/-! Each simultaneous eigenspace for the paired sign changes is stable
under every commuting endomorphism of the spin type. -/

noncomputable section
open scoped Classical
open Module Representation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
namespace ClassicalFPP.SectionSeven
namespace AxisSpin

variable {c d : ℕ} {W V : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Signs c) W}

private theorem detect (L : W →ₗ[ℂ] V) (h : ∃ w, L w ≠ 0)
    (s : Finset (Signs c)) :
    ∃ w, L w ≠ 0 ∧ ∀ t ∈ s, ∃ k : ℂ, ρ t w = k • w := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨w,hw⟩ := h
    exact ⟨w,hw,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨w,hw,he⟩ := ih
    have hh : ∃ z : ℂ, z*z=1 ∧ L (w + z • ρ a w) ≠ 0 := by
      by_cases hh : L (w + ρ a w) = 0
      · refine ⟨-1,by norm_num,fun hm ↦ ?_⟩
        rw [map_add] at hh
        rw [neg_one_smul,← sub_eq_add_neg,map_sub,sub_eq_zero] at hm
        rw [← hm,← two_smul ℂ] at hh
        exact hw ((smul_eq_zero.mp hh).resolve_left (by norm_num))
      exact ⟨1,one_mul 1,by rwa [one_smul]⟩
    obtain ⟨z,hz,hn⟩ := hh
    refine ⟨_,hn,fun t ht ↦ ?_⟩
    rcases Finset.mem_insert.mp ht with rfl|ht
    · refine ⟨z,?_⟩
      rw [map_add,map_smul,← End.mul_apply,← map_mul,
        show t*t=1 from by simpa only [signs_inv] using mul_inv_cancel t,
        map_one,End.one_apply,smul_add,smul_smul,hz,one_smul,add_comm]
    obtain ⟨b,hb⟩ := he t ht
    refine ⟨b,?_⟩
    rw [map_add,map_smul,hb,← End.mul_apply,← map_mul,mul_comm t a,map_mul,End.mul_apply,
      hb,map_smul,smul_add,smul_comm z b]

theorem detect_signs (ρ : Representation ℂ (Signs c) W)
    (L : W →ₗ[ℂ] V) (h : ∃ w, L w ≠ 0) :
    ∃ (χ : Signs c →* ℤˣ) (w : W), L w ≠ 0 ∧ ∀ t, ρ t w = ((χ t).val : ℂ) • w := by
  obtain ⟨w,hw,he⟩ := detect (ρ := ρ) L h Finset.univ
  choose z hz using fun t ↦ he t (Finset.mem_univ _)
  obtain ⟨χ,hχ⟩ := Restriction.signs_of_nonzero_vector ρ w
    (by rintro rfl; exact hw (map_zero _)) z hz
  exact ⟨χ,w,hw,fun t ↦ by rw [hχ,hz]⟩

variable [FiniteDimensional ℂ W] (H : AxisSpin d ρ)

include H in
theorem eigenline (χ : Signs c →* ℤˣ) {w : W} (hw : w ≠ 0)
    (he : ∀ t, ρ t w = ((χ t).val : ℂ) • w) (T : End ℂ W)
    (ht : ∀ t, Commute (ρ t) T) : ∃ z : ℂ, z • w = T w := by
  let S := ⨅ t, End.eigenspace (ρ t) ((χ t).val : ℂ)
  have hw' : w ∈ S := (Submodule.mem_iInf _).mpr fun t ↦ End.mem_eigenspace_iff.mpr (he t)
  have hv : T w ∈ S := (Submodule.mem_iInf _).mpr fun t ↦ End.mem_eigenspace_iff.mpr (by
    rw [← End.mul_apply,(ht t).eq,End.mul_apply,he,map_smul])
  let v : S := ⟨w,hw'⟩
  have hn : v ≠ 0 := fun e ↦ hw (congrArg Subtype.val e)
  let : Nontrivial S := ⟨v,0,hn⟩
  let F : SignFibre ρ S :=
    ⟨χ,S.subtype,fun s m ↦ End.mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp m.property) s)⟩
  have hf := F.multiplicity_one H S.subtype_injective
  obtain ⟨z,hz⟩ := (finrank_eq_one_iff_of_nonzero' v hn).mp hf ⟨T w,hv⟩
  exact ⟨z,congrArg Subtype.val hz⟩

#print axioms detect_signs
#print axioms eigenline
end AxisSpin
end ClassicalFPP.SectionSeven

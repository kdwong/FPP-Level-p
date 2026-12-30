import SharedGK.Modules.Basic
import ClassicalFPP.InfinitesimalCharacter

/-! A weight real on the simple coroots is real on all Cartan elements
on which the roots are real. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.PositiveCartan
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  (C : PositiveCartan L)

theorem root_coroot_real (a b : C.h.root) :
    (C.rootSystem.root a (C.rootSystem.coroot b)).im = 0 := by
  have he : algebraMap ℤ ℂ (C.rootSystem.pairingIn ℤ a b) =
      C.rootSystem.root a (C.rootSystem.coroot b) :=
    C.rootSystem.algebraMap_pairingIn ℤ a b
  rw [← he]
  simp

theorem real_of_real_coroots (μ : Module.Dual ℂ C.h)
    (hμ : ∀ b, C.rootBase.IsPos b → (μ (C.rootSystem.coroot b)).im = 0)
    (T : C.h) (hT : ∀ a, (C.rootSystem.root a T).im = 0) : (μ T).im = 0 := by
  let R := C.rootSystem
  have ht : T ∈ Submodule.span ℂ (R.coroot '' C.rootBase.support) := by
    rw [C.rootBase.span_coroot_support]
    simp
  have h : ∃ J : C.h, (∀ a, R.root a J = conj (R.root a T)) ∧ μ J = conj (μ T) := by
    clear hT
    induction ht using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,hb,rfl⟩ := hy
      exact ⟨R.coroot b,fun a ↦ (Complex.conj_eq_iff_im.mpr (C.root_coroot_real a b)).symm,
        (Complex.conj_eq_iff_im.mpr (hμ b (C.rootBase.isPos_of_mem_support hb))).symm⟩
    | zero => exact ⟨0,by simp,by simp⟩
    | add x y _ _ ih jh =>
      obtain ⟨U,hU,hμU⟩ := ih
      obtain ⟨V,hV,hμV⟩ := jh
      exact ⟨U+V,fun a ↦ by rw [map_add,hU,hV,map_add,map_add],
        by rw [map_add,hμU,hμV,map_add,map_add]⟩
    | smul c x _ ih =>
      obtain ⟨U,hU,hμU⟩ := ih
      exact ⟨conj c • U,fun a ↦ by simp only [map_smul,smul_eq_mul,map_mul,hU],
        by simp only [map_smul,smul_eq_mul,map_mul,hμU]⟩
  obtain ⟨J,hJ,hμJ⟩ := h
  have he : J = T := by
    apply R.flip.toPerfPair.injective
    apply LinearMap.ext_on (s := Set.range R.root) (by simp)
    rintro _ ⟨a,rfl⟩
    exact (hJ a).trans (Complex.conj_eq_iff_im.mpr (hT a))
  exact Complex.conj_eq_iff_im.mp (hμJ.symm.trans (congrArg μ he))

end ClassicalFPP.PositiveCartan

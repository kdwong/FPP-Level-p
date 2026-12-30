import SharedGK.Modules.Basic
import ClassicalFPP.InfinitesimalCharacter

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.PositiveCartan

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [IsKilling ℂ L] [Nontrivial L] (C : PositiveCartan L)

/-- If the root system were empty, the coroots would span the zero
Cartan subalgebra. Its normalizer is the whole algebra. -/
theorem root_exists : Nonempty C.h.root := by
  by_contra hn
  have he : Set.range C.rootSystem.coroot = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨i,_⟩ ↦ hn ⟨i⟩
  have ht := RootPairing.IsRootSystem.span_coroot_eq_top (P := C.rootSystem)
  rw [he,Submodule.span_empty] at ht
  have hzero (x : C.h) : x = 0 := by
    have h : x ∈ (⊥ : Submodule ℂ C.h) := by rw [ht]; trivial
    exact h
  have hz {X : L} (hX : X ∈ C.h) : X = 0 :=
    congrArg Subtype.val (hzero ⟨_,hX⟩)
  obtain ⟨X,hX⟩ := exists_ne (0 : L)
  apply hX
  apply hz
  rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := C.h)]
  apply (C.h.mem_normalizer_iff X).mpr
  intro Y hY
  rw [hz hY,lie_zero]
  exact C.h.zero_mem

theorem grading_negative : ∃ a : C.h.root, (a.val C.positiveElement).re < 0 := by
  let R := C.rootSystem
  let _ := R.indexNeg
  obtain ⟨a⟩ := C.root_exists
  rcases lt_or_gt_of_ne (C.regular a) with h|h
  · exact ⟨a,h⟩
  refine ⟨-a,?_⟩
  change (R.root (-a) C.positiveElement).re < 0
  rw [show R.root (-a) = -R.root a from R.root_eq_neg_iff.mpr rfl,
    LinearMap.neg_apply,Complex.neg_re]
  exact neg_neg_of_pos h

end ClassicalFPP.PositiveCartan

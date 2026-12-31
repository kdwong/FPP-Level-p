import SharedGK.Modules.Basic
import AlgebraicFPP.CartanIndependence

/-! Normalized parameters with prescribed values on all axes of a Cartan subalgebra. -/
noncomputable section
open LieAlgebra LieModule Module
set_option autoImplicit false
set_option maxHeartbeats 490000

namespace ClassicalFPP.PositiveCartan

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {I : Type} (C T : PositiveCartan g) (b : Basis I ℂ C.h)

theorem eq_of_axes (h : ∀ i, (b i).val ∈ T.h) : C.h = T.h := by
  have hl : C.h ≤ T.h := by
    have hs : Submodule.span ℂ (Set.range b) ≤
        T.h.toSubmodule.comap C.h.incl.toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
    rw [b.span_eq] at hs
    intro x hx
    exact hs (show (⟨x,hx⟩ : C.h) ∈ (⊤ : Submodule ℂ C.h) from Submodule.mem_top)
  refine le_antisymm hl ?_
  intro x hx
  have hn : x ∈ C.h.normalizer := by
    apply (C.h.mem_normalizer_iff x).mpr
    intro y hy
    have he : ⁅x,y⁆ = (0 : g) :=
      congrArg Subtype.val (trivial_lie_zero T.h T.h ⟨x,hx⟩ ⟨y,hl hy⟩)
    rw [he]
    exact C.h.zero_mem
  rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hn

theorem exists_parameter_of_axes (p : Dual ℂ T.h) (v : I → ℂ)
    (h : ∀ i, ∃ H : T.h, H.val = (b i).val ∧ p H = v i) :
    ∃ q : Dual ℂ C.h, C.centralCharacter q = T.centralCharacter p ∧ ∀ i, q (b i) = v i := by
  have he : C.h = T.h := C.eq_of_axes T b fun i ↦ by
    obtain ⟨H,hH,_⟩ := h i
    rw [← hH]; exact H.property
  rcases C with @⟨c,hc,Y,hY⟩
  rcases T with @⟨t,ht,Z,hZ⟩
  change c = t at he
  subst t
  refine ⟨p,centralCharacter_independent c Y Z hY hZ p,?_⟩
  intro i
  obtain ⟨H,hH,hp⟩ := h i
  exact (congrArg p (show b i = H from Subtype.ext hH.symm)).trans hp

#print axioms exists_parameter_of_axes
end ClassicalFPP.PositiveCartan

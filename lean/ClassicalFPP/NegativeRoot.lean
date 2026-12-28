import ClassicalFPP.InfinitesimalCharacter
import ClassicalFPP.RootGradedLeviDecomposition

/-! A negative root gives a nonzero vector outside the parabolic. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionSix

theorem negative_root_proper {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsKilling ℂ L] (C : PositiveCartan L) (H : C.h)
    (a : C.h.root) (ha : (a.1 H).re < 0) :
    nonnegativeRootSubalgebra C.h H ≠ ⊤ := by
  obtain ⟨v, hv, hne⟩ := a.1.exists_ne_zero
  have hpos : 0 < (a.1 (-H)).re := by rw [map_neg, Complex.neg_re]; exact neg_pos.mpr ha
  have hv' : v ∈ positiveRootSubalgebra C.h (-H) :=
    LieSubmodule.mem_iSup_of_mem a.1.toLinear (LieSubmodule.mem_iSup_of_mem hpos hv)
  have hd : Disjoint (nonnegativeRootSubalgebra C.h H).toSubmodule (positiveRootSubalgebra C.h (-H)).toSubmodule := by
    simpa only [nonnegativeRootSubalgebra, neg_neg] using
      (isCompl_positive_nonpositive_rootSubalgebra C.h (-H)).disjoint.symm
  intro ht
  exact hne (Submodule.disjoint_def.mp hd v (by rw [ht]; trivial) hv')

end ClassicalFPP.SectionSix

import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Projection

/-! Projection along one summand of a direct sum of Lie ideals. -/
noncomputable section
open LieAlgebra
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ABPTV

variable {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {J K : LieIdeal k L} (h : IsCompl J K)

/-- The projection parallel to the ideal K with values in the ideal J. -/
def idealLinearProjection (h : IsCompl J K) : L →ₗ[k] J :=
  J.toSubmodule.projectionOnto K.toSubmodule
    (LieSubmodule.isCompl_toSubmodule.mpr h)

theorem idealLinearProjection_left {x : L} (hx : x ∈ J) :
    idealLinearProjection h x = ⟨x,hx⟩ :=
  Submodule.projectionOnto_apply_of_mem_left
    (LieSubmodule.isCompl_toSubmodule.mpr h) hx

theorem idealLinearProjection_zero {x : L} :
    idealLinearProjection h x = 0 ↔ x ∈ K :=
  Submodule.projectionOnto_apply_eq_zero_iff
    (LieSubmodule.isCompl_toSubmodule.mpr h)

/-- Projection along a complementary ideal preserves the Lie bracket. -/
def idealProjection (h : IsCompl J K) : L →ₗ⁅k⁆ J where
  toLinearMap := idealLinearProjection h
  map_lie' {x y} := by
    have hs : J ⊔ K = ⊤ := codisjoint_iff.mp h.2
    obtain ⟨a,ha,b,hb,rfl⟩ := (LieSubmodule.mem_sup J K x).mp (by rw [hs]; trivial)
    obtain ⟨c,hc,d,hd,rfl⟩ := (LieSubmodule.mem_sup J K y).mp (by rw [hs]; trivial)
    change idealLinearProjection h ⁅a+b,c+d⁆ =
      ⁅idealLinearProjection h (a+b),idealLinearProjection h (c+d)⁆
    simp only [add_lie,lie_add,map_add,
      (idealLinearProjection_zero h).mpr hb, (idealLinearProjection_zero h).mpr hd,
      (idealLinearProjection_zero h).mpr (lie_mem_right k L K a d hd),
      (idealLinearProjection_zero h).mpr (lie_mem_left k L K b c hb),
      (idealLinearProjection_zero h).mpr (lie_mem_left k L K b d hb),
      add_zero,
      idealLinearProjection_left h ha,idealLinearProjection_left h hc,
      idealLinearProjection_left h (lie_mem_right k L J a c hc)]
    rfl

theorem idealProjection_left {x : L} (hx : x ∈ J) :
    idealProjection h x = ⟨x,hx⟩ := idealLinearProjection_left h hx

theorem idealProjection_zero {x : L} : idealProjection h x = 0 ↔ x ∈ K :=
  idealLinearProjection_zero h

end ClassicalFPP.ABPTV

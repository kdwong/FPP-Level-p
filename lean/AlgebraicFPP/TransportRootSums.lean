import SharedGK.Modules.Basic
import AlgebraicFPP.TransportCoroot

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
variable {g h : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [LieRing h] [LieAlgebra ℂ h] [FiniteDimensional ℂ h] [IsKilling ℂ h]

namespace PositiveCartan
variable {C : PositiveCartan g} {J : PositiveCartan h} (t : CartanTransport C.h J.h)
  (hp : t.Positive C.positiveElement J.positiveElement)

include hp

theorem transport_positive (α : C.h.root) :
    J.rootBase.IsPos (t.roots α) ↔ C.rootBase.IsPos α := by
  rw [J.rootBase_isPos_iff, C.rootBase_isPos_iff]
  exact (hp α).symm

/-- Simplicity is indecomposability in the positive system. -/
theorem transport_simple (α : C.h.root) : t.roots α ∈ J.simpleRoots ↔ α ∈ C.simpleRoots := by
  unfold simpleRoots
  rw [TauCeti.mem_support_iff_isPos_and_forall_ne_add,
    TauCeti.mem_support_iff_isPos_and_forall_ne_add, transport_positive t hp]
  apply and_congr_right
  intro _
  constructor
  · intro h i j hi hj eq
    apply h (t.roots i) (t.roots j) ((transport_positive t hp i).mpr hi) ((transport_positive t hp j).mpr hj)
    rw [t.roots_dual, t.roots_dual, t.roots_dual, eq, map_add]
  · intro h i j hi hj eq
    obtain ⟨i,rfl⟩ := t.roots.surjective i
    obtain ⟨j,rfl⟩ := t.roots.surjective j
    apply h i j ((transport_positive t hp i).mp hi) ((transport_positive t hp j).mp hj)
    apply t.dualEquiv.injective
    rw [map_add, ← t.roots_dual, ← t.roots_dual, ← t.roots_dual]
    exact eq


theorem transport_rho :
    t.dualEquiv C.rho = J.rho :=
  t.halfSum (fun α ↦ 0 < (α.val C.positiveElement).re)
    (fun β ↦ 0 < (β.val J.positiveElement).re) hp

/-- Naturality of the central character, including the shift by the
half-sum of positive roots. -/
theorem transport_centralCharacter (x : Module.Dual ℂ C.h) :
    (J.centralCharacter (t.dualEquiv x)).comp (envelopingCenterMapOfLieEquiv t.F) =
      C.centralCharacter x := by
  refine centralCharacter_comp_centerMap_of_shiftedWeight C J t.F t.e
    (fun H ↦ (t.eq H).symm) (fun X ↦ t.map_positive hp X.property) _ _ ?_
  intro H
  rw [← transport_rho t hp, ← map_add, t.dualEquiv_apply]

end PositiveCartan
end ClassicalFPP

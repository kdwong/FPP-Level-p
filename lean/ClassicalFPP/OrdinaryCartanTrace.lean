import ClassicalFPP.OrdinaryCentralTrace

/-! The trace on the nonnegative algebra evaluated after conjugation to a Cartan subalgebra. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] (H : g)
local notation "Q" => nonnegativeAdjointSubalgebra H
local notation "U" => positiveAdjointSpace H
variable [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (Y : h)

/-- At a central element of the Levi the full parabolic trace is the
sum of the strictly positive roots, counted in a conjugate Cartan. -/
theorem parabolic_trace_of_conjugation
    (hr : ∀ z : ℂ, ∀ T : g, T ≠ 0 → ⁅H,T⁆ = z • T → z.im = 0)
    (L : g ≃ₗ⁅ℂ⁆ g) (hl : L H = Y.val)
    (X : Q) (hc : ∀ T : g, ⁅H,T⁆ = 0 → ⁅X.val,T⁆ = 0) (Z : h) (hz : L X.val = Z.val) :
    LinearMap.trace ℂ (Q) (ad ℂ (Q) X) =
      ∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.val Y).re), α.val Z := by
  obtain ⟨D,hD,he⟩ := central_trace_on_positive H X hr hc
  have hrange : (U).map L.toLinearEquiv.toLinearMap = (positiveRootSubalgebra h Y).toSubmodule := by
    rw [map_positiveAdjointSpace,hl,positiveAdjointSpace_eq]
  let e : (U) ≃ₗ[ℂ] (positiveRootSubalgebra h Y) :=
    (Submodule.equivMapOfInjective L.toLinearEquiv.toLinearMap L.injective (U)).trans
      (LinearEquiv.ofEq _ _ hrange)
  have he' (v : U) : (e v : g) = L v.val := rfl
  have ha (v : positiveRootSubalgebra h Y) : (e.conj D v : g) = ⁅Z.val,v.val⁆ := by
    change (e (D (e.symm v)) : g) = _
    rw [he',hD,LieEquiv.map_lie,hz,← he',e.apply_symm_apply]
  exact he.trans (((LinearMap.trace_conj' D e).symm).trans
    (SectionFour.positiveRoot_trace_eq_sum h Y Z (e.conj D) ha))

end ClassicalFPP

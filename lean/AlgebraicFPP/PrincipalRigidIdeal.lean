import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFactorShift

/-! Rigidity of a semisimple ideal under a second direct product decomposition. -/
noncomputable section
open Module LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 470000

namespace ClassicalFPP.CompactFactor

variable {L S W K : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing S] [LieAlgebra ℂ S] [LieRing W] [LieAlgebra ℂ W] [LieRing K] [LieAlgebra ℂ K]

private theorem first_is_fixed (u : (L × S) ≃ₗ⁅ℂ⁆ (L × W))
    (h : ∀ x, (u (x,0)).1 = x) (x : L) : u (x,0) = (x,0) := by
  refine Prod.ext (h x) ?_
  have hperfect : derivedSeries ℂ L 1 = ⊤ := by
    let : HasCentralRadical ℂ L := ⟨by rw [radical_eq_bot, LieAlgebra.center_eq_bot]⟩
    have h' := TauCeti.sup_center_derivedSeries_eq_top ℂ L
    simpa only [LieAlgebra.center_eq_bot, bot_sup_eq] using h'
  let f := (LinearMap.snd ℂ L W).comp (u.toLinearEquiv.toLinearMap.comp (LinearMap.inl ℂ L S))
  have hx : x ∈ Submodule.span ℂ {v : L | ∃ a b : L, ⁅a,b⁆ = v} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq,hperfect]
    exact Submodule.mem_top
  suffices Submodule.span ℂ {v : L | ∃ a b : L, ⁅a,b⁆ = v} ≤ f.ker from this hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,b,rfl⟩
  obtain ⟨⟨y,z⟩,hy⟩ := u.surjective (b,0)
  change u (y,z) = (b,0) at hy
  have he : u (⁅a,y⁆,0) = ⁅u (a,0),(b,0)⁆ := by
    rw [← hy,← u.map_lie]
    change _ = u (⁅a,y⁆,⁅(0 : S),z⁆)
    rw [zero_lie]
  have hb : ⁅a,y⁆ = ⁅a,b⁆ := by
    rw [← h ⁅a,y⁆,he]
    change ⁅(u (a,0)).1,b⁆ = _
    rw [h]
  change (u (⁅a,b⁆,0)).2 = 0
  rw [← hb,he]
  exact lie_zero _

theorem first_summand_fixed (e : (L × S) ≃ₗ⁅ℂ⁆ K) (v : (L × W) ≃ₗ⁅ℂ⁆ K)
    (h : ∀ x, (v.symm (e (x,0))).1 = x) (x : L) : e (x,0) = v (x,0) :=
  v.symm.injective ((first_is_fixed (e.trans v.symm) h x).trans
    (v.symm_apply_apply (x,0)).symm)

#print axioms first_summand_fixed
end ClassicalFPP.CompactFactor

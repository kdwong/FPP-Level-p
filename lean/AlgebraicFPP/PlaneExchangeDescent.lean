import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeCoupling

/-! A vector of the least local type in the submodule of the adjacent type. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    (d : Mat →ₗ⁅ℂ⁆ End ℂ W) {s t : ℂ} {v : W}

def descend (a b : ℂ) (v : W) :=
  (b * (b-1)) • lower d a v - (b-1) • middle d a (d V v) - upper d a (d V (d V v))

variable {d} (e : High d s t v)
include e

theorem High.XV : d X (d V v) = 0 := by rw [commX,e.first,map_zero]
theorem High.XVV : d X (d V (d V v)) = 0 := by rw [commX,e.XV,map_zero]

theorem High.descend : High d (s-1) (t+1) (descend d (s+t) (s-t) v) := by
  let h := e.toWt
  constructor
  · refine (((h.lower _).smul _).sub (((h.byV.middle _).smul _).at_eq (by ring) rfl)).sub ?_
    exact (h.byV.byV.upper _).at_eq (by ring) (by ring)
  · rw [PlaneExchange.descend,map_sub,map_sub,map_smul,map_smul,Xlower h e.first rfl,
      Xmiddle h.byV e.XV (by ring),Xupper h.byV.byV e.XVV (by ring)]
    simp
  · rw [PlaneExchange.descend,map_sub,map_sub,map_smul,map_smul,Ulower e.second,
      Umiddle (e.UV e.second),Uupper (e.UVV e.second)]
    module

omit e

theorem top_component (w : W) (h : Wt d s t w)
    (hx : d X w = 0) (hu : d U (d U w) = 0) :
    High d s t ((s-t+2) • w - d V (d U w)) := by
  have xu : d X (d U w) = 0 := by
    rw [act,brXU,hx,map_zero,map_zero,LinearMap.zero_apply,add_zero]
  refine ⟨(h.smul _).sub (h.byU.byV.at_eq (by ring) (by ring)),?_,?_⟩
  · rw [map_sub,map_smul,hx,commX,xu,map_zero,smul_zero,sub_zero]
  · rw [map_sub,map_smul,h.byU.UV hu]
    module

#print axioms High.descend
#print axioms top_component
end ClassicalFPP.SectionSeven.PlaneExchange

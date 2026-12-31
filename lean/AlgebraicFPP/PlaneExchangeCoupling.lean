import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeWeights

/-! Highest component in the first compact simple factor. -/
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

def lower (a : ℂ) (v : W) := a • d P v + d Q (d Y v)
def middle (a : ℂ) (v : W) := a • d M v + (2:ℂ) • d N (d Y v)
def upper (a : ℂ) (v : W) := a • d R v - d Z (d Y v)

variable {d} {a : ℂ}

theorem commX (v : W) : d X (d V v) = d V (d X v) := by
  rw [act,brXV,map_zero,LinearMap.zero_apply,add_zero]

theorem commU (v : W) : d U (d Y v) = d Y (d U v) := by
  rw [act,brUY,map_zero,LinearMap.zero_apply,add_zero]

theorem Wt.lower (e : Wt d s t v) (a : ℂ) :
    Wt d (s-1) (t+1) (lower d a v) :=
  ((e.byP.smul a).at_eq (by ring) rfl).add (e.byY.byQ.at_eq (by ring) (by ring))

theorem Wt.middle (e : Wt d s t v) (a : ℂ) :
    Wt d s t (middle d a v) :=
  ((e.byM.smul a).at_eq (by ring) (by ring)).add
    ((e.byY.byN.smul 2).at_eq (by ring) (by ring))

theorem Wt.upper (e : Wt d s t v) (a : ℂ) :
    Wt d (s+1) (t-1) (upper d a v) :=
  ((e.byR.smul a).at_eq rfl (by ring)).sub (e.byY.byZ.at_eq (by ring) (by ring))

variable (e : Wt d s t v) (hv : d X v = 0) (ha : a = s+t)
include e hv ha

theorem Xlower : d X (lower d a v) = 0 := by
  rw [lower,map_add,map_smul,act d X P,act d X Q,brXP,brXQ,e.XY hv,hv,
    map_zero,zero_add,map_neg,LinearMap.neg_apply,map_zero,LinearMap.zero_apply,
    add_zero,map_smul,ha]
  module

theorem Xmiddle : d X (middle d a v) = 0 := by
  rw [middle,map_add,map_smul,map_smul,act d X M,act d X N,brXM,brXN,e.XY hv,hv,
    map_zero,zero_add,map_neg,map_add,LinearMap.neg_apply,LinearMap.add_apply,
    map_zero,LinearMap.zero_apply,add_zero,map_smul,ha]
  module

theorem Xupper : d X (upper d a v) = 0 := by
  rw [upper,map_sub,map_smul,act d X R,act d X Z,brXR,brXZ,e.XY hv,hv,
    map_zero,zero_add,map_zero,LinearMap.zero_apply,add_zero,map_smul,ha,sub_self]

omit e hv ha

theorem Ulower (h : d U v = 0) : d U (lower d a v) = middle d a v := by
  rw [lower,middle,map_add,map_smul,act d U P,act d U Q,brUP,brUQ,commU,h,
    map_zero,zero_add,map_zero,map_zero,zero_add,map_add,LinearMap.add_apply,two_smul]

variable {v'' : W}
theorem Umiddle (h : d U v = t • v'') :
    d U (middle d a v) = t • middle d a v'' - (2:ℂ) • upper d a v := by
  rw [middle,middle,upper,map_add,map_smul,map_smul,act d U M,act d U N,brUM,brUN,
    commU,h,map_smul,map_smul,map_smul,map_neg,map_add,LinearMap.neg_apply,LinearMap.add_apply]
  module

theorem Uupper (h : d U v = t • v'') :
    d U (upper d a v) = t • upper d a v'' := by
  rw [upper,upper,map_sub,map_smul,act d U R,act d U Z,brUR,brUZ,commU,h,
    map_smul,map_smul,map_smul,map_zero,LinearMap.zero_apply,add_zero,LinearMap.zero_apply,add_zero]
  module

#print axioms Xmiddle
#print axioms Umiddle
end ClassicalFPP.SectionSeven.PlaneExchange

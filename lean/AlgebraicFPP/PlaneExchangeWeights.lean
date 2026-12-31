import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeBasis

/-! The two compact raising operators in a single exchange. -/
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

theorem act (a b : Mat) (w : W) :
    d a (d b w) = d b (d a w) + d ⁅a,b⁆ w := by
  rw [d.map_lie,Ring.lie_def,LinearMap.sub_apply]
  change _ = d b (d a w) + (d a (d b w) - d b (d a w))
  abel

structure Wt (s t : ℂ) (v : W) : Prop where
  left : d h₁ v = s • v
  right : d h₂ v = t • v

structure High (s t : ℂ) (v : W) : Prop extends Wt d s t v where
  first : d X v = 0
  second : d U v = 0

variable {d}

theorem shifted {H Z' : Mat} {a u : ℂ} (hZ : ⁅H,Z'⁆ = a • Z')
    (hev : d H v = s • v) (he : s + a = u) :
    d H (d Z' v) = u • d Z' v := by
  rw [act d H,hZ,hev,map_smul,map_smul,LinearMap.smul_apply,← add_smul,he]

namespace Wt
variable (e : Wt d s t v) {s' t' : ℂ} {w : W}

theorem smul (a : ℂ) (e : Wt d s t v) : Wt d s t (a • v) :=
  ⟨by rw [map_smul,e.left,smul_comm],by rw [map_smul,e.right,smul_comm]⟩

include e

theorem add (f : Wt d s t w) : Wt d s t (v+w) :=
  ⟨by rw [map_add,e.left,f.left,smul_add],by rw [map_add,e.right,f.right,smul_add]⟩

theorem sub (f : Wt d s t w) : Wt d s t (v-w) :=
  ⟨by rw [map_sub,e.left,f.left,smul_sub],by rw [map_sub,e.right,f.right,smul_sub]⟩

theorem at_eq (h : s = s') (k : t = t') : Wt d s' t' v := h ▸ k ▸ e

theorem byX : Wt d (s + 1) (t + 1) (d X v) :=
  ⟨shifted br1X e.left rfl, shifted br2X e.right rfl⟩

theorem byY : Wt d (s + -1) (t + -1) (d Y v) :=
  ⟨shifted br1Y e.left rfl, shifted br2Y e.right rfl⟩

theorem byU : Wt d (s + 1) (t + -1) (d U v) :=
  ⟨shifted br1U e.left rfl, shifted br2U e.right rfl⟩

theorem byV : Wt d (s + -1) (t + 1) (d V v) :=
  ⟨shifted br1V e.left rfl, shifted br2V e.right rfl⟩

theorem byP : Wt d (s + -1) (t + 1) (d P v) :=
  ⟨shifted br1P e.left rfl, shifted br2P e.right rfl⟩

theorem byQ : Wt d (s + 0) (t + 2) (d Q v) :=
  ⟨shifted br1Q e.left rfl, shifted br2Q e.right rfl⟩

theorem byM : Wt d (s + 0) (t + 0) (d M v) :=
  ⟨shifted br1M e.left rfl, shifted br2M e.right rfl⟩

theorem byN : Wt d (s + 1) (t + 1) (d N v) :=
  ⟨shifted br1N e.left rfl, shifted br2N e.right rfl⟩

theorem byR : Wt d (s + 1) (t + -1) (d R v) :=
  ⟨shifted br1R e.left rfl, shifted br2R e.right rfl⟩

theorem byZ : Wt d (s + 2) (t + 0) (d Z v) :=
  ⟨shifted br1Z e.left rfl, shifted br2Z e.right rfl⟩

theorem XY (h : d X v = 0) : d X (d Y v) = (s + t) • v := by
  rw [act,brXY,h,map_zero,zero_add,map_add,LinearMap.add_apply,e.left,e.right,add_smul]

theorem UV (h : d U v = 0) : d U (d V v) = (s - t) • v := by
  rw [act,brUV,h,map_zero,zero_add,map_sub,LinearMap.sub_apply,e.left,e.right,sub_smul]

theorem UVV (h : d U v = 0) : d U (d V (d V v)) =
    (2 * (s - t - 1)) • d V v := by
  rw [act,brUV,e.UV h,map_smul,map_sub,LinearMap.sub_apply,e.byV.left,e.byV.right]
  module

end Wt
#print axioms Wt.UVV
end ClassicalFPP.SectionSeven.PlaneExchange

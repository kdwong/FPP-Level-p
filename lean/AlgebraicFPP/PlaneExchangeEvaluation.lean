import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeDescent

/-! Evaluation of the exchange on the least local type produced from an adjacent vector. -/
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

variable {F : Type} [AddCommGroup F] [Module ℂ F] (φ : W →ₗ[ℂ] F) {σ u : ℂ}

/-- Evaluation laws on either triangular parabolic. The factor σ
equals 1 for the upper nilradical and −1 for the lower. -/
structure Evaluation (σ u : ℂ) : Prop where
  nonzero : σ ≠ 0
  negative : ∀ x, φ (d P x) = σ • φ (d V x)
  diagonal : ∀ x, φ (d M x) = (σ * (2*u+4)) • φ x
  positive : ∀ x, φ (d R x) = (-σ) • φ (d U x)
  highest : ∀ x, φ (d N x) = (-σ) • φ (d X x)
  second : ∀ x, φ x = 0 → φ (d Q x) = 0
  first : ∀ x, φ x = 0 → φ (d Z x) = 0

variable {d φ} (a : Evaluation d φ σ u) (e : High d s t v)
include a e
theorem Evaluation.descend (hy : φ (d Y v) = 0)
    (hz : φ (d Y (d V (d V v))) = 0) :
    φ (descend d (s+t) (s-t) v) =
      (σ * (s+t) * (s-t-1) * (s-t-2*u)) • φ (d V v) := by
  have hl : φ (lower d (s+t) v) = ((s+t) * σ) • φ (d V v) := by
    rw [lower,map_add,map_smul,a.negative,a.second _ hy,add_zero,smul_smul]
  have hm : φ (middle d (s+t) (d V v)) =
      ((s+t)*σ*(2*u+2)) • φ (d V v) := by
    rw [middle,map_add,map_smul,map_smul,a.diagonal,a.highest,
      e.byV.XY e.XV,map_smul]
    module
  have hu : φ (upper d (s+t) (d V (d V v))) =
      (-(s+t)*σ*2*(s-t-1)) • φ (d V v) := by
    rw [upper,map_sub,map_smul,a.positive,a.first _ hz,sub_zero,e.UVV e.second,map_smul]
    module
  rw [PlaneExchange.descend,map_sub,map_sub,map_smul,map_smul,hl,hm,hu]
  module

#print axioms Evaluation.descend
end ClassicalFPP.SectionSeven.PlaneExchange

import AlgebraicFPP.SpinLoweredValue
import AlgebraicFPP.SpinCircleMultiplier

/-! The angular multiplier follows from the value on weight zero.
Only division by the positive shift is required at a singular parameter. -/

noncomputable section
open LieAlgebra Module CategoryTheory
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.CircleBlock
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
  {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] {h e f : g} {z : ℂ}

/-- The two opposite parabolic evaluations give multipliers $z-1$ and
$z+1$ after projection from the circle weight $2s$ to weight zero.
Consequently normalization on weight zero determines the entire
weight-two transition, even at $z=1$. -/
theorem adjacent_ratio (π : g →ₗ⁅ℂ⁆ End ℂ V) (σ : g →ₗ⁅ℂ⁆ End ℂ W)
    (T : V →ₗ[ℂ] W) (hT : ∀ X v, T (π X v) = σ X (T v))
    (L : V →ₗ[ℂ] E) (R : W →ₗ[ℂ] E) (a : E ≃ₗ[ℂ] E)
    (tr : IsSl2Triple h e f) (hz : z + 1 ≠ 0)
    (hL : ∀ v, L (π h v) = (z + 1) • L v) (he : ∀ v, L (π e v) = 0)
    (hR : ∀ w, R (σ h w) = (z - 1) • R w) (hf : ∀ w, R (σ f w) = 0)
    (h₀ : ∀ v, π (rotation e f) v = 0 → a (R (T v)) = L v)
    {s : ℂ} (hs : s = 1 ∨ s = -1) {v : V} (hv : π (rotation e f) v = (2*s) • v) :
    a (R (T v)) = ratio z • L v := by
  have hw : σ (rotation e f) (T v) = (2*s) • T v := by rw [← hT,hv,map_smul]
  have hu := h₀ _ (sends_to_zero π tr hs hv)
  rw [hT,lowered_target σ R hR hf hs hw,map_smul,lowered_source π L hL he hs hv] at hu
  calc
    _ = (z+1)⁻¹ • ((z+1) • a (R (T v))) := (inv_smul_smul₀ hz _).symm
    _ = ratio z • L v := by rw [hu,smul_smul,ratio,div_eq_inv_mul]

end ClassicalFPP.SectionSeven.CircleBlock

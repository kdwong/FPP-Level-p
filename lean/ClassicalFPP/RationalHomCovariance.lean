import ClassicalFPP.RationalInvariantHom

noncomputable section

open WithConv

namespace ClassicalFPP.RationalComodule

variable {B N W V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup V] [Module ℂ V]
  (e : TauCeti.Comodule ℂ B N) (d : TauCeti.Comodule ℂ B W) (c : TauCeti.Comodule ℂ B V)
  (hB : AlgebraicPointsSeparate B)

local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Covariant actions on source and target induce the covariant difference action on Hom. -/
theorem homComodule_action_covariant
    (ρ : N →ₗ[ℂ] Module.End ℂ V) (τ : N →ₗ[ℂ] Module.End ℂ W)
    (α : N →ₗ[ℂ] Module.End ℂ (W →ₗ[ℂ] V))
    (hα : ∀ x f w, α x f w = ρ x (f w) - f (τ x w))
    (hρ : ∀ (p : Points) x v,
      atPoint p.ofConv c (ρ x v) = ρ (atPoint p.ofConv e x) (atPoint p.ofConv c v))
    (hτ : ∀ (p : Points) x w,
      atPoint p.ofConv d (τ x w) = τ (atPoint p.ofConv e x) (atPoint p.ofConv d w))
    (p : Points) (x : N) (f : W →ₗ[ℂ] V) :
    atPoint p.ofConv (homComodule d c hB) (α x f) =
      α (atPoint p.ofConv e x) (atPoint p.ofConv (homComodule d c hB) f) := by
  apply LinearMap.ext
  intro w
  have he : atPoint (p⁻¹).ofConv d (τ (atPoint p.ofConv e x) w) =
      τ x (atPoint (p⁻¹).ofConv d w) := by
    rw [hτ, ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
  simp only [homComodule_atPoint, hα, map_sub, hρ, he]

end ClassicalFPP.RationalComodule

import ClassicalFPP.CoordinateConjugation
import ClassicalFPP.RationalPointSeparation

noncomputable section

open TauCeti.Comodule WithConv
open scoped ComplexConjugate

namespace ClassicalFPP.RationalComodule

variable {B V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private theorem invariantForm_balance
    (γ : CoordinateConjugation B) (c : TauCeti.Comodule ℂ B V)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hH : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) x y,
      H (atPoint (γ.point p).ofConv c x) (atPoint p.ofConv c y) = H x y)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (x y : V) :
    H x (atPoint p.ofConv c y) = H (atPoint (γ.point p⁻¹).ofConv c x) y := by
  have h := hH p (atPoint (γ.point p⁻¹).ofConv c x) y
  rw [γ.point_inv, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at h
  simpa only [γ.point_inv] using h

/-- The adjoint of an equivariant rational map is rational whenever the
reference form is right-separating and both original forms are invariant.
The form on the other module may be degenerate or indefinite. -/
theorem hermitianAdjoint_colinear
    (γ : CoordinateConjugation B) (hB : AlgebraicPointsSeparate B)
    (c : TauCeti.Comodule ℂ B V) (d : TauCeti.Comodule ℂ B W)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hHnd : H.SeparatingRight)
    (K : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (hH : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) x y,
      H (atPoint (γ.point p).ofConv c x) (atPoint p.ofConv c y) = H x y)
    (hK : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) x y,
      K (atPoint (γ.point p).ofConv d x) (atPoint p.ofConv d y) = K x y) :
    letI := c
    letI := d
    ∀ (F : Hom ℂ B V W) (A : W →ₗ[ℂ] V),
      (∀ v w, H v (A w) = K (F.toLinearMap v) w) →
      A.rTensor B ∘ₗ d.coact = c.coact ∘ₗ A := by
  letI := c
  letI := d
  intro F A hadj
  apply colinear_of_algebraicPoints hB
  intro p w
  let p₀ : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  apply sub_eq_zero.mp
  apply hHnd
  intro t
  rw [map_sub]
  apply sub_eq_zero.mpr
  calc
    _ = K (F.toLinearMap t) (atPoint p d w) := hadj t _
    _ = K (atPoint (γ.point p₀⁻¹).ofConv d (F.toLinearMap t)) w :=
      invariantForm_balance γ d K hK p₀ (F.toLinearMap t) w
    _ = K (F.toLinearMap (atPoint (γ.point p₀⁻¹).ofConv c t)) w :=
      congrArg (fun x ↦ K x w) (atPoint_natural (γ.point p₀⁻¹).ofConv F.toLinearMap F.map_coact t)
    _ = H (atPoint (γ.point p₀⁻¹).ofConv c t) (A w) := (hadj _ w).symm
    _ = H t (atPoint p c (A w)) := (invariantForm_balance γ c H hH p₀ t (A w)).symm

end ClassicalFPP.RationalComodule


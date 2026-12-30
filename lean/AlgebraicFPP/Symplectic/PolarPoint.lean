import AlgebraicFPP.Symplectic.PolarInterpolation
import ClassicalFPP.CoordinateConjugation

/-! Polar interpolation of regular functions on an affine group. -/

noncomputable section
open WithConv Module
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactMultiplicity.PositiveSpectrum

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] (γ : CoordinateConjugation B)
  {T : End ℂ B} (h : PositiveSpectrum T) (p : WithConv (B →ₐ[ℂ] ℂ))
  (h1 : T 1 = 1) (hmul : ∀ a b, T (a * b) = T a * T b)

local notation "f" => h.interpolate p.ofConv.toLinearMap

include h hmul in
theorem interpolate_mul (z : ℂ) (a b : B) : f z (a * b) = f z a * f z b := by
  induction a using h.induction with
  | zero => simp
  | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul]
  | eig s a ha =>
    induction b using h.induction with
    | zero => simp
    | add u v hu hv => rw [mul_add, map_add, hu, hv, map_add, mul_add]
    | eig t b hb =>
      have hab : T (a * b) = Complex.exp ((s + t : ℝ) : ℂ) • (a * b) := by
        rw [hmul, ha, hb, Complex.ofReal_add, Complex.exp_add,
          smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [h.interpolate_eigen _ _ (s + t) _ hab, h.interpolate_eigen _ _ s _ ha,
        h.interpolate_eigen _ _ t _ hb, weight_add, AlgHom.toLinearMap_apply, map_mul]
      simp only [AlgHom.toLinearMap_apply]
      ring

include h h1 in
theorem interpolate_one (z : ℂ) : f z 1 = 1 := by
  have ht : T 1 = Complex.exp ((0 : ℝ) : ℂ) • (1 : B) := by simp [h1]
  rw [h.interpolate_eigen _ _ 0 _ ht]
  simp [weight]

/-- The multiplicativity of the eigenvalues extends the linear
interpolation to a family of complex points of the affine group. -/
def polarPoint (h : PositiveSpectrum T) (p : WithConv (B →ₐ[ℂ] ℂ))
    (h1 : T 1 = 1) (hmul : ∀ a b, T (a * b) = T a * T b) (z : ℂ) :
    WithConv (B →ₐ[ℂ] ℂ) :=
  toConv
    { toFun := h.interpolate p.ofConv.toLinearMap z
      map_zero' := map_zero _
      map_one' := h.interpolate_one p h1 z
      map_add' := map_add _
      map_mul' := h.interpolate_mul p hmul z
      commutes' := fun a ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, h.interpolate_one p h1,
          smul_eq_mul, mul_one, Algebra.algebraMap_self_apply] }

include h h1 hmul in
/-- If conjugation exchanges the weights $t$ and $-t$, and translation
by the positive element carries the conjugate point to the original
point, the interpolating points over the real axis are fixed. -/
theorem polarPoint_fixed
    (hconj : ∀ t : ℝ, ∀ a : B, T a = Complex.exp (t : ℂ) • a →
      T (γ.equiv a) = Complex.exp ((-t : ℝ) : ℂ) • γ.equiv a)
    (hshift : ∀ a, (γ.point p).ofConv (T a) = p.ofConv a) (x : ℝ) :
    γ.point (h.polarPoint p h1 hmul x) = h.polarPoint p h1 hmul x := by
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  induction a using h.induction with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | eig t a ha =>
    have he : Complex.exp (t : ℂ) * conj (p.ofConv (γ.equiv a)) = p.ofConv a := by
      have h₀ := hshift a
      rwa [ha, map_smul, smul_eq_mul, CoordinateConjugation.point_apply] at h₀
    change conj (f x (γ.equiv a)) = f x a
    rw [h.interpolate_eigen _ _ (-t) _ (hconj t a ha), h.interpolate_eigen _ _ t _ ha,
      map_mul, weight_real, mul_assoc, AlgHom.toLinearMap_apply, he]
    rfl

include h h1 hmul in
/-- On any one such orbit a regular function is determined by its
restriction to the fixed points. -/
theorem point_eq_of_fixed
    (hconj : ∀ t : ℝ, ∀ a : B, T a = Complex.exp (t : ℂ) • a →
      T (γ.equiv a) = Complex.exp ((-t : ℝ) : ℂ) • γ.equiv a)
    (hshift : ∀ a, (γ.point p).ofConv (T a) = p.ofConv a)
    (a b : B)
    (hab : ∀ q : WithConv (B →ₐ[ℂ] ℂ), γ.point q = q → q.ofConv a = q.ofConv b) :
    p.ofConv a = p.ofConv b := by
  have he : (fun z ↦ f z a) = fun z ↦ f z b :=
    entire_eq_of_real (h.analytic _ _) (h.analytic _ _) fun x ↦
      hab _ (h.polarPoint_fixed γ p h1 hmul hconj hshift x)
  exact (h.interpolate_neg_I _ a).symm.trans ((congrFun he _).trans (h.interpolate_neg_I _ b))

end ClassicalFPP.CompactMultiplicity.PositiveSpectrum

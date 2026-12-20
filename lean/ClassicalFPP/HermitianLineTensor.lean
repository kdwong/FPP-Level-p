import ClassicalFPP.RationalLineTwistTensor
import ClassicalFPP.CoordinateConjugation
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

noncomputable section

open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A positive sesquilinear form is separating on the left. -/
theorem separatingLeft_of_positive_re (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : ∀ x, x ≠ 0 → 0 < (b x x).re) : b.SeparatingLeft := by
  intro x hx
  by_contra hne
  have hp := hb x hne
  rw [hx x, Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

/-- A scalar identification of a line trivializes its tensor product with a coefficient. -/
def lineTensorTrivialization (φ : U ≃ₗ[ℂ] ℂ) : (U ⊗[ℂ] W) ≃ₗ[ℂ] W :=
  (φ.rTensor W).trans (TensorProduct.lid ℂ W)

@[simp] theorem lineTensorTrivialization_tmul (φ : U ≃ₗ[ℂ] ℂ) (x : U) (w : W) :
    lineTensorTrivialization φ (x ⊗ₜ[ℂ] w) = φ x • w := rfl

/-- Tensor a Hermitian coefficient form with the positive line form defined by φ. -/
def lineTensorHermitianForm (φ : U ≃ₗ[ℂ] ℂ) (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) :
    (U ⊗[ℂ] W) →ₗ⋆[ℂ] (U ⊗[ℂ] W) →ₗ[ℂ] ℂ :=
  (LinearMap.comp b (lineTensorTrivialization φ).toLinearMap).compl₂
    (lineTensorTrivialization φ).toLinearMap

@[simp] theorem lineTensorHermitianForm_tmul (φ : U ≃ₗ[ℂ] ℂ)
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (x y : U) (v w : W) :
    lineTensorHermitianForm φ b (x ⊗ₜ[ℂ] v) (y ⊗ₜ[ℂ] w) = conj (φ x) * φ y * b v w := by
  change b (φ x • v) (φ y • w) = _
  simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul] <;> ring

theorem lineTensorHermitianForm_symm (φ : U ≃ₗ[ℂ] ℂ)
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hb : b.IsSymm) : (lineTensorHermitianForm φ b).IsSymm :=
  ⟨fun x y ↦ hb.eq (lineTensorTrivialization φ x) (lineTensorTrivialization φ y)⟩

/-- Tensoring with a positive line preserves positivity in both directions. -/
theorem lineTensorHermitianForm_positive_iff (φ : U ≃ₗ[ℂ] ℂ)
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) :
    (∀ x, x ≠ 0 → 0 < (lineTensorHermitianForm φ b x x).re) ↔
      ∀ w, w ≠ 0 → 0 < (b w w).re := by
  let e := lineTensorTrivialization (W := W) φ
  constructor
  · intro h w hw
    have hn : e.symm w ≠ 0 := fun he ↦ hw (e.symm.injective (he.trans (map_zero e.symm).symm))
    have hp := h (e.symm w) hn
    change 0 < (b (e (e.symm w)) (e (e.symm w))).re at hp
    simpa only [e.apply_symm_apply] using hp
  · intro h x hx
    exact h (e x) (fun he ↦ hx (e.injective (he.trans (map_zero e).symm)))

/-- Compatible scalar identifications make the tensor-line comparison an exact
isometry for every coefficient form, including indefinite forms. -/
theorem lineTensorHermitianForm_cancel (e : U ≃ₗ[ℂ] V) (φ : U ≃ₗ[ℂ] ℂ)
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (x y : U ⊗[ℂ] W) :
    lineTensorHermitianForm (e.symm.trans φ) b (e.rTensor W x) (e.rTensor W y) =
      lineTensorHermitianForm φ b x y := by
  have he (z : U ⊗[ℂ] W) :
      lineTensorTrivialization (e.symm.trans φ) (e.rTensor W z) = lineTensorTrivialization φ z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z t hz ht => simp only [map_add, hz, ht]
    | tmul u w => simp only [LinearEquiv.rTensor_tmul, lineTensorTrivialization_tmul,
        LinearEquiv.trans_apply, e.symm_apply_apply]
  change b (lineTensorTrivialization (e.symm.trans φ) (e.rTensor W x))
    (lineTensorTrivialization (e.symm.trans φ) (e.rTensor W y)) = _
  rw [he, he]
  rfl

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]

/-- A unitary scalar character and an invariant coefficient form give an
invariant positive-line tensor form at all conjugate algebraic point pairs. -/
theorem lineTensorHermitianForm_atPoint (γ : CoordinateConjugation B)
    (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B W)
    (φ : U ≃ₗ[ℂ] ℂ) (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (a : (B →ₐ[ℂ] ℂ) → ℂ) (ha : ∀ p u, atPoint p c u = a p • u)
    (hunit : ∀ p : WithConv (B →ₐ[ℂ] ℂ), conj (a (γ.point p).ofConv) * a p.ofConv = 1)
    (hb : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) v w,
      b (atPoint (γ.point p).ofConv d v) (atPoint p.ofConv d w) = b v w)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (x y : U ⊗[ℂ] W) :
    lineTensorHermitianForm φ b (atPoint (γ.point p).ofConv (tensorCoactionWith c d) x)
      (atPoint p.ofConv (tensorCoactionWith c d) y) = lineTensorHermitianForm φ b x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul u v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul u' w =>
      rw [show atPoint (γ.point p).ofConv (tensorCoactionWith c d) (u ⊗ₜ[ℂ] v) =
          atPoint (γ.point p).ofConv c u ⊗ₜ[ℂ] atPoint (γ.point p).ofConv d v from atPoint_tensor _ c d u v,
        show atPoint p.ofConv (tensorCoactionWith c d) (u' ⊗ₜ[ℂ] w) =
          atPoint p.ofConv c u' ⊗ₜ[ℂ] atPoint p.ofConv d w from atPoint_tensor _ c d u' w,
        ha, ha, lineTensorHermitianForm_tmul, lineTensorHermitianForm_tmul]
      simp only [φ.map_smul, smul_eq_mul, map_mul, hb]
      calc
        _ = (conj (a (γ.point p).ofConv) * a p.ofConv) * (conj (φ u) * φ u' * b v w) := by ring
        _ = _ := by rw [hunit, one_mul]

/-- A rational linear isometry transports invariance of a sesquilinear form. -/
theorem hermitianForm_atPoint_of_isometryEquiv (γ : CoordinateConjugation B)
    (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V) (e : U ≃ₗ[ℂ] V)
    (bU : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (bV : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (he : e.toLinearMap.rTensor B ∘ₗ c.coact = d.coact ∘ₗ e.toLinearMap)
    (hform : ∀ x y, bV (e x) (e y) = bU x y)
    (hc : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) x y,
      bU (atPoint (γ.point p).ofConv c x) (atPoint p.ofConv c y) = bU x y)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (x y : V) :
    bV (atPoint (γ.point p).ofConv d x) (atPoint p.ofConv d y) = bV x y := by
  have hpoint (q : B →ₐ[ℂ] ℂ) (z : V) :
      atPoint q d z = e (atPoint q c (e.symm z)) := by
    have h := atPoint_natural q e.toLinearMap he (e.symm z)
    change atPoint q d (e (e.symm z)) = e (atPoint q c (e.symm z)) at h
    rwa [e.apply_symm_apply] at h
  calc
    _ = bU (atPoint (γ.point p).ofConv c (e.symm x)) (atPoint p.ofConv c (e.symm y)) := by
      rw [hpoint, hpoint, hform]
    _ = bU (e.symm x) (e.symm y) := hc p _ _
    _ = bV x y := by rw [← hform, e.apply_symm_apply, e.apply_symm_apply]

end ClassicalFPP

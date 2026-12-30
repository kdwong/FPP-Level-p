import AlgebraicFPP.Symplectic.PolarPoint
import AlgebraicFPP.Symplectic.PolarSpectrum
import ClassicalFPP.SectionTenQuotientReductive

/-! The real points of a closed subgroup of a compact real form
separate its complex regular functions. -/

noncomputable section
open WithConv Module
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactMultiplicity
open RationalComodule SectionTen ABPTV

variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  (hA : AlgebraicPointsSeparate A) (hB : AlgebraicPointsSeparate B)
  (γ : CoordinateConjugation A) (δ : CoordinateConjugation B)
  (r : A →ₐc[ℂ] B) (hr : ∀ x, δ.equiv (r x) = r (γ.equiv x))
  (y : Module.Dual ℂ A) (hy : ∀ p : Points A, ∀ x, y (leftTranslate p x) = y x)
  (hself : (regularForm γ y).IsSymm) (hpos : ∀ x ≠ 0, 0 < (regularForm γ y x x).re)
  (hs : Function.Surjective r)

local notation "θ" => pointPullback r (F := ℂ)
local notation "T" => fun p : Points B ↦ leftTranslate ((θ) p)

include hA in
private theorem orbit_finite (p : Points B) (v : A) :
    ∃ S : Submodule ℂ A, FiniteDimensional ℂ S ∧ v ∈ S ∧
      ∀ w ∈ S, (T) p w ∈ S := by
  let S := Submodule.span ℂ (Set.range fun k ↦ (T) k v)
  have he (k : Points B) : (T) k v ∈ S := Submodule.subset_span ⟨k, rfl⟩
  refine ⟨S, finite_orbit r v, ?_, ?_⟩
  · have h := he 1
    change leftTranslate ((θ) 1) v ∈ S at h
    rwa [map_one, translate_one hA] at h
  · intro w hw
    refine Submodule.span_induction (p := fun x _ ↦ (T) p x ∈ S) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨k, rfl⟩
      change leftTranslate ((θ) p) (leftTranslate ((θ) k) v) ∈ S
      rw [translate_twice hA, ← map_mul]
      exact he (k * p)
    · rw [map_zero]; exact S.zero_mem
    · intro u w _ _ hu hw
      rw [map_add]
      exact S.add_mem hu hw
    · intro c w _ hw
      rw [map_smul]
      exact S.smul_mem c hw

include hA hB hr hy hself hpos hs in
/-- On the ambient coordinate algebra translation by $p\bar p^{-1}$
is the product of the adjoint of translation by $p$ and translation
by $p$. Its positive eigenspaces span, and their images span the
coordinate algebra of the subgroup. -/
theorem positive_translation (p : Points B) :
    PositiveSpectrum (leftTranslate (p * δ.point p⁻¹)) := by
  let q := p * δ.point p⁻¹
  have hu : δ.point (δ.point p⁻¹)⁻¹ = p := by
    rw [δ.point_inv, δ.point_involutive, inv_inv]
  have hq : δ.point q⁻¹ = q := by
    unfold q
    rw [mul_inv_rev, δ.point_mul, hu]
  have ht (v w : A) : regularForm γ y ((T) q v) w = regularForm γ y v ((T) q w) := by
    simpa only [hq] using restricted_adjoint hA γ δ r hr y hy q v w
  have hp (v : A) (hv : v ≠ 0) : 0 < (regularForm γ y v ((T) q v)).re := by
    have hn : (T) p v ≠ 0 := by
      intro he
      have he' := congrArg (leftTranslate (((θ) p)⁻¹)) he
      change leftTranslate (((θ) p)⁻¹) (leftTranslate ((θ) p) v) =
        leftTranslate (((θ) p)⁻¹) 0 at he'
      rw [translate_twice hA, mul_inv_cancel, translate_one hA, map_zero] at he'
      exact hv he'
    have h := restricted_adjoint hA γ δ r hr y hy (δ.point p⁻¹) v ((T) p v)
    change regularForm γ y (leftTranslate ((θ) (δ.point (δ.point p⁻¹)⁻¹)) v)
      (leftTranslate ((θ) p) v) =
      regularForm γ y v (leftTranslate ((θ) (δ.point p⁻¹)) (leftTranslate ((θ) p) v)) at h
    rw [hu, translate_twice hA, ← map_mul] at h
    exact (hpos _ hn).trans_eq (congrArg Complex.re h)
  have h := PositiveSpectrum.of_locally_finite («T» := (T) q) (regularForm γ y) hself hpos
    ht hp (orbit_finite hA r q)
  exact h.quotient r.toAlgHom.toLinearMap (restriction_translate hB r q) hs

include hA hB hr hy hself hpos hs in
/-- Density for any quotient of the coordinate Hopf algebra compatible
with conjugation. This applies to disconnected subgroups as well. -/
theorem quotient_fixed_points_separate (a b : B)
    (hab : ∀ p : Points B, δ.point p = p → p.ofConv a = p.ofConv b) : a = b := by
  apply hB
  intro f
  let p : Points B := toConv f
  let q := p * δ.point p⁻¹
  have h : PositiveSpectrum (leftTranslate q) :=
    positive_translation hA hB γ δ r hr y hy hself hpos hs p
  have h1 : leftTranslate q 1 = 1 := by
    apply hB
    intro l
    exact (leftTranslate_eval q (toConv l) 1).trans ((map_one _).trans (map_one l).symm)
  refine h.point_eq_of_fixed δ p h1 (translate_product hB q) ?_ ?_ a b hab
  · intro t z hz
    have hq : δ.point q = q⁻¹ := by
      unfold q
      rw [δ.point_mul, δ.point_involutive, mul_inv_rev, δ.point_inv, inv_inv]
    have he := conjugate_translate hB δ q z
    rw [hz, hq, δ.equiv.map_smulₛₗ, ← Complex.exp_conj,
      Complex.conj_ofReal] at he
    have he' := congrArg (leftTranslate q) he
    rw [map_smul, translate_twice hB, inv_mul_cancel, translate_one hB] at he'
    rw [Complex.ofReal_neg, Complex.exp_neg]
    exact (inv_smul_smul₀ (Complex.exp_ne_zero (t : ℂ)) _).symm.trans
      (congrArg (fun v ↦ (Complex.exp (t : ℂ))⁻¹ • v) he')
  · intro x
    rw [leftTranslate_eval]
    have he : q * δ.point p = p := by
      simp only [q, δ.point_inv, inv_mul_cancel_right]
    rw [he]

end ClassicalFPP.CompactMultiplicity

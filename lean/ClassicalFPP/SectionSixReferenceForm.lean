import ClassicalFPP.CompactAlgebraicCoefficientForm
import ClassicalFPP.CompactHermitian
import ClassicalFPP.SeparatingPointRestriction

/-! The reference inner product from the inducing evaluation. -/

noncomputable section
open MeasureTheory ClassicalFPP.RationalComodule
open scoped ComplexConjugate Classical InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {K C V E : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  (κ : K →* WithConv (C →ₐ[ℂ] ℂ))
  (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
  (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
  (γ : CoordinateConjugation C) (hfixed : ∀ k, γ.point (κ k) = κ k)

include hsep hc hfixed in
/-- The evaluation space may be infinite dimensional, as happens for
the discrete series of the plane factors. Only regular coefficient
functions of the compact group are integrated. -/
theorem reference_of_evaluation
    (c : TauCeti.Comodule ℂ C V) (ε : V →ₗ[ℂ] E)
    (he : ∀ v, (∀ k, ε (atPoint (κ k).ofConv c v) = 0) → v = 0) :
    ∃ H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ,
      H.IsSymm ∧ (∀ v, v ≠ 0 → 0 < (H v v).re) ∧
      (∀ k x y, H (atPoint (κ k).ofConv c x) (atPoint (κ k).ofConv c y) = H x y) ∧
      ∃ (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (Λ : (K → ℂ) →ₗ[ℂ] ℂ),
        ∀ x y, H x y = Λ (fun k ↦ b (ε (atPoint (κ k).ofConv c x))
          (ε (atPoint (κ k).ofConv c y))) := by
  have hstar (k : K) (a : C) : (κ k).ofConv (γ.equiv a) = conj ((κ k).ofConv a) := by
    have h := γ.point_apply (κ k) a
    rw [hfixed] at h
    exact (Complex.conj_conj _).symm.trans (congrArg conj h.symm)
  let f (a : C) (k : K) := (κ k⁻¹).ofConv a
  have hcont (a : C) : Continuous (f a) := (hc a).comp continuous_inv
  have hint (a : C) : Integrable (f a) (Measure.haar (G := K)) :=
    (hcont a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ ∫ k, f a k ∂Measure.haar
      map_add' := fun a b ↦ by
        simpa only [f, map_add] using integral_add (hint a) (hint b)
      map_smul' := fun z a ↦ by simp only [f, map_smul, integral_smul, RingHom.id_apply] }
  have hreal (a : C) : L (γ.equiv a) = conj (L a) := by
    change (∫ k, f (γ.equiv a) k ∂Measure.haar) = conj (∫ k, f a k ∂Measure.haar)
    simp only [f, hstar, integral_conj]
  have hpos (a : C) (ha : a ≠ 0) : 0 < (L (γ.equiv a * a)).re := by
    obtain ⟨k, hk⟩ : ∃ k, (κ k).ofConv a ≠ 0 := by
      by_contra! h
      exact ha (hsep _ _ fun k ↦ by rw [h, map_zero])
    have ht (l : K) : (f (γ.equiv a * a) l).re = ‖(κ l⁻¹).ofConv a‖ ^ 2 := by
      simp only [f, map_mul, hstar, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h := integral_pos_of_integrable_nonneg_nonzero (μ := Measure.haar (G := K))
      (Complex.continuous_re.comp (hcont (γ.equiv a * a))) (hint _).re
      (fun l ↦ by change 0 ≤ (f _ l).re; rw [ht]; positivity)
      (x := k⁻¹) (by change (f _ k⁻¹).re ≠ 0; rw [ht, inv_inv]; positivity)
    change 0 < RCLike.re (∫ l, f (γ.equiv a * a) l ∂Measure.haar)
    rw [← integral_re (hint _)]
    exact h
  have htr (k : K) (a : C) :
      L (atPoint (κ k).ofConv (inferInstance : TauCeti.Comodule ℂ C C) a) = L a := by
    change (∫ l, (κ l⁻¹).ofConv _ ∂Measure.haar) = ∫ l, (κ l⁻¹).ofConv a ∂Measure.haar
    simpa only [regular_eval_atPoint_mul, f, mul_inv_rev, inv_inv] using
      (integral_mul_left_eq_self (f a) k⁻¹ (μ := Measure.haar))
  let e := Module.Free.chooseBasis ℂ E
  obtain ⟨H, hs, hp, hi, Λ, hΛ⟩ :=
    exists_coordinate_compact_reference_form c ε e κ hsep he γ hstar L hreal hpos htr
  exact ⟨H, hs, hp, hi, ((finitelySupportedPairing (innerₛₗ ℂ)).comp
    e.repr.toLinearMap).compl₂ e.repr.toLinearMap, Λ, hΛ⟩

end ClassicalFPP.SectionSix

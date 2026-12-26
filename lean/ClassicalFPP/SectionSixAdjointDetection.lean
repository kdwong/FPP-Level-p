import ClassicalFPP.SectionSixAxisDetection
import ClassicalFPP.SectionFourDeformation

/-! From adjoint evaluation on the compact fibre to detection in the
fixed compact realization of the standard modules. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

/-- A nonzero harmonic projection of the adjoint evaluation detects a
compact summand. The projections are orthogonal for the reference form. -/
theorem detected_component {ι D V W : Type*} [Fintype ι]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (P : ι → End ℂ D) (hp : ∑ i, P i = LinearMap.id)
    (B : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ) (hb : ∀ d, d ≠ 0 → 0 < (B d d).re)
    (ho : ∀ i x, B x (P i x) = B (P i x) (P i x))
    (Φ : D →ₗ[ℂ] V) (ev : Dual ℂ V) (p : D) (ha : ∀ d, ev (Φ d) = B p d)
    (C : D →ₗ[ℂ] W) (allowed : Set ι)
    (hc : ∀ i, i ∉ allowed → C.comp (P i) = 0) (h : C p ≠ 0) :
    ∃ i ∈ allowed, Φ (P i p) ≠ 0 := by
  obtain ⟨i, hi, hv⟩ := SectionFour.exists_detected_summand P hp C allowed hc p h
  have hne : P i p ≠ 0 := fun hz ↦ hv (hz ▸ map_zero C)
  refine ⟨i, hi, fun hz ↦ ?_⟩
  have he := ha (P i p)
  rw [ho, hz, map_zero] at he
  exact (hb _ hne).ne (by rw [← he, Complex.zero_re])

/-- Real Lie algebra elements tensored with compact vectors span the
complexified tensor product. -/
theorem exists_real_pair {g U : Type*} [AddCommGroup g] [Module ℝ g]
    [AddCommGroup U] [Module ℂ U]
    (L : Dual ℂ ((ℂ ⊗[ℝ] g) ⊗[ℂ] U)) (x : (ℂ ⊗[ℝ] g) ⊗[ℂ] U) (hx : L x ≠ 0) :
    ∃ Y : g, ∃ u : U, L (((1 : ℂ) ⊗ₜ[ℝ] Y) ⊗ₜ[ℂ] u) ≠ 0 := by
  by_contra! hn
  apply hx
  clear hx
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero L
  | add x y hx hy => rw [map_add, hx, hy, zero_add]
  | tmul Z u =>
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, hx, hy, zero_add]
    | tmul c Y =>
      have h : c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h, TensorProduct.smul_tmul, hn]

namespace IntegralDatum.Column
variable {R : IntegralDatum} {I : Finset (Fin R.f)} (T : R.Column I)
  {ι g V : Type} [Fintype ι] [AddCommGroup g] [Module ℝ g]
  [AddCommGroup V] [Module ℂ V] (U : Submodule ℂ V)

abbrev Target :=
  (Fin R.f → ℂ) ⊗[ℂ] (⋀[ℂ]^(T.op.degree R.odd.card) (Fin R.f → ℂ))

/-- Compact evaluation and decomposition in the detecting tensor product.
The projected map takes values in the first-column fibre of the harmonic
shape, with all plane vectors fixed. The index set may contain several
signed constituents. -/
structure Evaluation (T : R.Column I) (U : Submodule ℂ V)
    (Δ : (ℂ ⊗[ℝ] g) →ₗ[ℂ] End ℂ V) (allowed : Set ι)
    (types : ι → Submodule ℂ V) (u : R.AxisWedge) where
  Φ : ((ℂ ⊗[ℝ] g) ⊗[ℂ] U) →ₗ[ℂ] V
  action : ∀ (Y : g) (v : U),
    Φ (((1 : ℂ) ⊗ₜ[ℝ] Y) ⊗ₜ[ℂ] v) = Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) v.val
  P : ι → End ℂ ((ℂ ⊗[ℝ] g) ⊗[ℂ] U)
  sum_id : ∑ i, P i = LinearMap.id
  maps_to : ∀ i d, Φ (P i d) ∈ types i
  B : ((ℂ ⊗[ℝ] g) ⊗[ℂ] U) →ₗ⋆[ℂ] ((ℂ ⊗[ℝ] g) ⊗[ℂ] U) →ₗ[ℂ] ℂ
  positive : ∀ d, d ≠ 0 → 0 < (B d d).re
  orthogonal : ∀ i x, B x (P i x) = B (P i x) (P i x)
  ev : Dual ℂ V
  axis : Fin R.f → g
  vector : U
  coefficient : Fin R.f → ℂ
  moving : ∀ i ∈ I, coefficient i ≠ 0
  fixed : ∀ i ∉ I, coefficient i = 0
  adjoint : ∀ d, ev (Φ d) =
    B (∑ j, coefficient j • (((1 : ℂ) ⊗ₜ[ℝ] axis j) ⊗ₜ[ℂ] vector)) d
  harmonic : ((ℂ ⊗[ℝ] g) ⊗[ℂ] U) →ₗ[ℂ] T.Target
  support : ∀ i, i ∉ allowed → harmonic.comp (P i) = 0
  on_axes : ∀ j ∈ I, harmonic (((1 : ℂ) ⊗ₜ[ℝ] axis j) ⊗ₜ[ℂ] vector) =
    Pi.basisFun ℂ _ j ⊗ₜ[ℂ] T.op.act R j u

variable {T U}
theorem Evaluation.detect {Δ : (ℂ ⊗[ℝ] g) →ₗ[ℂ] End ℂ V} {allowed : Set ι}
    {types : ι → Submodule ℂ V} {u : R.AxisWedge} (E : T.Evaluation U Δ allowed types u)
    {z : ℂ} (hz : R.HodgeSign z) (hu : u ∈ R.axisFibre z) (hne : u ≠ 0)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hp : ∀ v, v ≠ 0 → 0 < (H v v).re) :
    ∃ i ∈ allowed, ∃ (Y : g) (v : U) (w : types i),
      H w (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) v.val) ≠ 0 := by
  let p := ∑ j, E.coefficient j • (((1 : ℂ) ⊗ₜ[ℝ] E.axis j) ⊗ₜ[ℂ] E.vector)
  have he : E.harmonic p = T.projected E.coefficient u := by
    unfold p projected
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ I
    · rw [map_smul, E.on_axes j hj]
    rw [E.fixed j hj, zero_smul, zero_smul, map_zero]
  have hn : E.harmonic p ≠ 0 := he ▸ T.projected_ne_zero hz E.coefficient E.moving hu hne
  obtain ⟨i, hi, hw⟩ := detected_component E.P E.sum_id E.B E.positive E.orthogonal
    E.Φ E.ev p E.adjoint E.harmonic allowed E.support hn
  let w := E.Φ (E.P i p)
  have hv : ((H w).comp E.Φ) (E.P i p) ≠ 0 := by
    change H w w ≠ 0
    intro h
    exact (hp w hw).ne (by rw [h, Complex.zero_re])
  obtain ⟨Y, v, hy⟩ := exists_real_pair _ _ hv
  rw [LinearMap.comp_apply, E.action] at hy
  exact ⟨i, hi, Y, v, ⟨w, E.maps_to i _⟩, hy⟩

end IntegralDatum.Column
end ClassicalFPP.SectionSix

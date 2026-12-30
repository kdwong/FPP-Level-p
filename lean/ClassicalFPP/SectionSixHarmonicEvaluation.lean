import ClassicalFPP.SectionSixColumnProjection
import ClassicalFPP.SectionSixDerivative
import ClassicalFPP.SectionSixFiniteTypes

/-! Adjoint evaluation on the original compact realization. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open Module
open scoped ComplexConjugate
set_option quotPrecheck false
namespace IntegralDatum.Column
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)

variable {A g₀ K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [Group K] {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g₀)} [P.Presentation]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {γ : PairConjugation P} {S : Ray → Representations.{0} P}
  (C : CompactAction κ γ S) (δ : CompactType A)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "ρ" => compactAt κ (S o)
local notation "σ" => typeAt κ δ
local notation "U" => isotypic (σ) (ρ)
local notation "ρU" => (isotypicSubrepresentation (σ) (ρ)).toRepresentation
local notation "AdK" => ((pointRepresentation P.adjoint).comp κ : Representation ℂ K (ℂ ⊗[ℝ] g₀))

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {ι : Type} [Fintype ι]
  {R : IntegralDatum} {I : Finset (Fin R.f)} (T : R.Column I)
  {z : ℂ} {M : Type} [AddCommGroup M] [Module ℂ M]


/-- A harmonic column and the moving split covector determine the
adjoint of the infinitesimal action. No choice of projections on the
induced representation is needed. -/
theorem harmonic_evaluation
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (τ : ι → CompactType A)
    (hd : ∀ i j, i ≠ j → IsEmpty ((typeAt κ (τ i)).Equiv (typeAt κ (τ j))))
    (hfull : (⨆ i, isotypic (typeAt κ (τ i)) (Representation.tprod (AdK) (σ))) = ⊤)
    (H : (Fin δ.dim → ℂ) →ₗ⋆[ℂ] (Fin δ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hs : H.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < (H v v).re)
    (hi : ∀ k x y, H ((σ) k x) ((σ) k y) = H x y)
    (e : (σ).Equiv (ρU)) (y : R.Tableau → Fin δ.dim → ℂ)
    (F : R.HarmonicRestriction z M ℂ)
    (m : M) (hm : m ≠ 0) (f : Dual ℂ C.F)
    (hf : ∀ t, f (C.ev (e (y t)).val) = F.extract (F.coefficient m t))
    (B : 𝔤 →ₗ⋆[ℂ] 𝔤 →ₗ[ℂ] ℂ)
    (hb : ∀ v, v ≠ 0 → 0 < (B v v).re)
    (hbi : ∀ k x y, B ((AdK) k x) ((AdK) k y) = B x y)
    (a : Fin R.f → g₀) (b : Fin R.f → ℂ)
    (hmov : ∀ i ∈ I, b i ≠ 0) (hfix : ∀ i ∉ I, b i = 0)
    (ha : ∀ x, C.ζ x = ∑ i, conj (b i) * B ((1 : ℂ) ⊗ₜ[ℝ] a i) x)
    (r : 𝔤 →ₗ[ℂ] Fin R.f → Fin R.f → ℂ)
    (hr : ∀ i ∈ I, ∀ j, r ((1 : ℂ) ⊗ₜ[ℝ] a i) j =
      if i = j then Pi.basisFun ℂ _ i else 0)
    {V : Type} [AddCommGroup V] [Module ℂ V] (η : Representation ℂ K V)
    (Q : T.HarmonicProjection (AdK) (σ) η (fun i ↦ (1 : ℂ) ⊗ₜ[ℝ] a i)
      r y H) :
    ∃ (z' : ℂ) (u : R.AxisWedge), R.HodgeSign z' ∧ u ∈ R.axisFibre z' ∧ u ≠ 0 ∧
      Nonempty (T.Evaluation (U) C.direction
        {i | Occurs (typeAt κ (τ i)) η}
        (fun i ↦ isotypic (typeAt κ (τ i)) (ρ)) u) := by
  let : FiniteDimensional ℂ (isotypicSubrepresentation (σ) (ρ)).toSubmodule :=
    Module.Finite.equiv e.toLinearEquiv
  let : FiniteDimensional ℂ (U) := Module.Finite.equiv e.toLinearEquiv
  let J := transportedForm H e
  have hj : J.IsSymm := ⟨fun x y ↦ hs.eq (e.symm x) (e.symm y)⟩
  have hjp (v : U) (hv : v ≠ 0) : 0 < (J v v).re :=
    hp (e.symm v) (fun h ↦ hv (e.symm.toLinearEquiv.injective
      (h.trans (map_zero e.symm.toLinearEquiv).symm)))
  obtain ⟨w, hw⟩ := represents_coefficient J hj hjp (f.comp (C.ev.comp (U).subtype))
  let y' := fun t ↦ e (y t)
  obtain ⟨hu, hn⟩ := R.firstColumn_adjoint F y' J hj m hm w
    (fun t ↦ (hw (y' t)).symm.trans (hf t))
  have hsat : Saturated y H (e.symm w) := by
    intro t ht
    apply F.saturation (m := m) (T := t)
    intro h
    apply ht
    have he : J (y' t) w = H (y t) (e.symm w) := by
      change H (e.toLinearEquiv.symm (e.toLinearEquiv (y t))) _ = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
    rw [← he, ← hj.eq w (y' t), ← hw (y' t)]
    have h₀ := hf t
    rw [h, map_zero] at h₀
    exact (congrArg (starRingEnd ℂ) h₀).trans (map_zero _)
  have hv := tensor_spectrum_transport (AdK) e (fun i ↦ typeAt κ (τ i)) hfull
  obtain ⟨p, hsum, hmem, horth⟩ := compact_resolution κ hsep hc τ
    (Representation.tprod (AdK) (ρU)) hd hv (productForm B J)
    (productForm_positive B J hj hjp hb)
    (productForm_invariant B J (AdK) (ρU) hbi (transportedForm_invariant H e hi))
  refine ⟨conj z, R.firstColumn y' J w, hodge_sign_of_mem hu hn, hu, hn, ⟨{
    Φ := (C.derivative δ).toLinearMap
    action := fun Y v ↦ C.derivative_tmul δ ((1 : ℂ) ⊗ₜ[ℝ] Y) v
    P := p
    sum_id := hsum
    maps_to := fun i d ↦ intertwiner_mem_isotypic (typeAt κ (τ i)) (C.derivative δ) (hmem i d)
    B := productForm B J
    positive := productForm_positive B J hj hjp hb
    orthogonal := horth
    ev := f.comp C.ev
    axis := a
    vector := w
    coefficient := b
    moving := hmov
    fixed := hfix
    adjoint := C.derivative_adjoint δ a b B J f w ha hw
    harmonic := Q.coefficients e
    support := ?_
    on_axes := fun i h ↦ by
      change Q.coefficients e (((1 : ℂ) ⊗ₜ[ℝ] a i) ⊗ₜ[ℂ] w) =
        Pi.basisFun ℂ _ i ⊗ₜ[ℂ] T.op.act R i
          (R.firstColumn (fun t ↦ e (y t)) (transportedForm H e) w)
      rw [firstColumn_transport y H e]
      exact Q.coefficients_axis e i h w hsat (hr i h) }⟩⟩
  intro i h
  apply LinearMap.ext
  intro x
  exact Q.coefficients_zero e (typeAt κ (τ i)) h _ (hmem i x)

end IntegralDatum.Column
end ClassicalFPP.SectionSix

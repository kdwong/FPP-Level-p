import ClassicalFPP.ExternalBottomLayer

noncomputable section
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFour

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates B g}
  {X : GKModule P} {γ : PairConjugation P}

/-- Real rescaling preserves the invariant Hermitian form. -/
def pairFormRealScale (H : X.InvariantHermitianForm γ) (r : ℝ) :
    X.InvariantHermitianForm γ where
  toForm := (r : ℂ) • H.toForm
  hermitian := ⟨fun v w ↦ by
    change star ((r : ℂ) * H.toForm v w) = (r : ℂ) * H.toForm w v
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, H.hermitian.eq]
    exact mul_comm _ _⟩
  lieInvariant := by
    intro z v w
    change (r : ℂ) * H.toForm (X.action z v) w = _
    rw [H.lieInvariant]
    rfl
  compactInvariant := by
    intro p v w
    change (r : ℂ) * H.toForm _ _ = _
    rw [H.compactInvariant]
    rfl

@[simp] theorem pairFormRealScale_apply (H : X.InvariantHermitianForm γ)
    (r : ℝ) (v w : X.V) :
    (pairFormRealScale H r).toForm v w = (r : ℂ) * H.toForm v w := rfl

theorem pairFormRealScale_ne_zero (H : X.InvariantHermitianForm γ)
    {r : ℝ} (hr : r ≠ 0) (hH : H.toForm ≠ 0) :
    (pairFormRealScale H r).toForm ≠ 0 :=
  smul_ne_zero (by exact_mod_cast hr) hH

theorem pairFormRealScale_nondegenerate (H : X.InvariantHermitianForm γ)
    {r : ℝ} (hr : r ≠ 0) (hH : H.toForm.Nondegenerate) :
    (pairFormRealScale H r).toForm.Nondegenerate := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  constructor
  · intro v hv
    exact hH.1 v fun w ↦ (mul_eq_zero.mp (hv w)).resolve_left hr'
  · intro v hv
    exact hH.2 v fun w ↦ (mul_eq_zero.mp (hv w)).resolve_left hr'

section Embedding

universe u

variable {U V : Type u} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]

/-- A positive target of a bottom-layer embedding makes the source
positive after multiplication by its common real comparison scalar. -/
theorem bottomLayerFormEmbedding_positive_scale
    {b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ} {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    {r : ℝ} {S : Submodule ℂ U} {T : Submodule ℂ V}
    (e : BottomLayerFormEmbedding b H r S T)
    (hpos : ∀ v : T, v ≠ 0 → 0 < (H v v).re) :
    ∀ v : S, v ≠ 0 → 0 < (((r : ℂ) • b) v v).re := by
  intro v hv
  have he : e.map v ≠ 0 := fun hz ↦ hv (e.injective (hz.trans (map_zero e.map).symm))
  have hp := hpos (e.map v) he
  rw [e.form_eq] at hp
  exact hp

end Embedding

end ClassicalFPP.SectionFour

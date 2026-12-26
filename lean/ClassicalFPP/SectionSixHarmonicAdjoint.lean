import ClassicalFPP.SectionSixMultiplicity
import ClassicalFPP.CompactOrthogonality

/-! The signed residual column of the vector representing evaluation. -/

noncomputable section

open Representation Module
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The representing vector of a coefficient in a finite-dimensional
Hermitian space. -/
theorem represents_coefficient [FiniteDimensional ℂ V]
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : H.IsSymm)
    (hp : ∀ v, v ≠ 0 → 0 < (H v v).re) (L : Dual ℂ V) :
    ∃ w, ∀ v, L v = H w v := by
  let : InnerProductSpace.Core ℂ V := positiveHermitianCore H hs hp
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  let w := (InnerProductSpace.toDual ℂ V).symm L.toContinuousLinearMap
  refine ⟨w, fun v ↦ ?_⟩
  exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := v) (y := L.toContinuousLinearMap)).symm

namespace IntegralDatum
variable {R : IntegralDatum} {z : ℂ}
  {M : Type} [AddCommGroup M] [Module ℂ M]

theorem HodgeSign.conjugate (hz : R.HodgeSign z) : R.HodgeSign (conj z) := by
  intro hm
  rw [← map_pow, hz hm, map_pow, map_neg, map_one]

/-- Coordinates in the first exterior column with all positive plane
vectors filled, computed by pairing with the harmonic column tensors. -/
def firstColumn (R : IntegralDatum) (t : R.Tableau → V)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] R.AxisWedge :=
  R.realColumn.comp (LinearMap.pi fun T ↦ H (t T))

/-- Passing to the adjoint conjugates the Hodge eigenvalue. In
particular, the two signed constituents at middle height may differ
between restriction and adjoint evaluation. -/
theorem firstColumn_adjoint
    (F : R.HarmonicRestriction z M ℂ)
    (t : R.Tableau → V) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : H.IsSymm)
    (m : M) (hm : m ≠ 0) (w : V)
    (h : ∀ T, H w (t T) = F.extract (F.coefficient m T)) :
    R.firstColumn t H w ∈ R.axisFibre (conj z) ∧ R.firstColumn t H w ≠ 0 := by
  let u := fun T ↦ F.extract (F.coefficient m T)
  have he (T) : H (t T) w = conj (u T) := (hs.eq w (t T)).symm.trans (congrArg _ (h T))
  change R.realColumn (fun T ↦ H (t T) w) ∈ _ ∧ R.realColumn (fun T ↦ H (t T) w) ≠ 0
  simp only [he]
  constructor
  · apply R.realColumn_mem
    · intro S s
      have h' := congrArg (starRingEnd ℂ) (F.signs m S s)
      simpa only [u, map_mul, axisCharacterScalar, map_intCast] using h'
    · intro hmid S
      have h' := congrArg (starRingEnd ℂ) (F.hodge m hmid S)
      have he' : conj (middleHodgeCoefficient hmid S) = middleHodgeCoefficient hmid S := by
        rw [middleHodgeCoefficient_sign hmid S, map_intCast]
      simpa only [u, map_mul, he'] using h'
  · intro hx
    apply hm
    apply F.restriction_injective
    rw [map_zero]
    apply Subtype.ext
    change R.realColumn u = 0
    apply (axisExteriorBasis (I := Fin R.f) R.odd.card).equivFun.injective
    funext S
    let b := axisExteriorBasis (I := Fin R.f) R.odd.card
    change b.coord S (R.realColumn u) = b.coord S 0
    rw [R.realColumn_coord, map_zero]
    apply (starRingEnd ℂ).injective
    rw [map_zero]
    exact (R.realColumn_coord (fun T ↦ conj (u T)) S).symm.trans
      ((congrArg (b.coord S) hx).trans (map_zero _))

end IntegralDatum
end ClassicalFPP.SectionSix

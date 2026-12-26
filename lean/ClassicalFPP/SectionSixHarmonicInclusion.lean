import ClassicalFPP.SectionSixDiagonalRotations
import ClassicalFPP.SectionSixCoefficientVectors
import ClassicalFPP.SectionSixOrientedFibre

/-! The harmonic restriction obtained by coefficient duality. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open Representation
open scoped ComplexConjugate
namespace IntegralDatum

variable {K L U V : Type} [Group K] [Group L]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {R : IntegralDatum} {z : ℂ} {σ : Representation ℂ L V}
  {F : R.OrientedFibre σ} {δ : Representation ℂ K U}
  {ρ : Representation ℂ K R.SmallSpace} {φ : L →* K}

/-- The component on the prescribed positive plane axes, regarded as
an exterior column on the remaining orthogonal axes. -/
def remainingColumn (R : IntegralDatum) : R.ColumnSpace R.odd.card →ₗ[ℂ] R.AxisWedge :=
  R.realColumn.comp R.tableauBasis.equivFun.toLinearMap

/-- Realization of the signed lowest type in the column tensors.
The homomorphism φ includes the inducing compact group. The square
of the Hodge eigenvalue will follow from compact occurrence. -/
structure HarmonicInclusion (F : R.OrientedFibre σ) (δ : Representation ℂ K U)
    (ρ : Representation ℂ K R.SmallSpace) (φ : L →* K) (z : ℂ) where
  j : δ.IntertwiningMap (R.columnRepresentation ρ R.odd.card)
  injective : Function.Injective j
  planes : ∀ i a, ρ (φ (F.torus i)) (Pi.basisFun ℂ _ a) =
    rotationScalar (R.plusAxis i) (R.minusAxis i) a • Pi.basisFun ℂ _ a
  lines : ∀ s a, ρ (φ (F.sign s)) (Pi.basisFun ℂ _ a) =
    signScalar s a • Pi.basisFun ℂ _ a
  signed : ∀ (hm : R.Mid) u, middleHodge hm (R.remainingColumn (j u)) =
    z • R.remainingColumn (j u)

namespace HarmonicInclusion
variable (D : HarmonicInclusion F δ ρ φ z)

theorem signed_entry (hm : R.Mid) (S : R.Subset) (u : U) :
    middleHodgeCoefficient hm S * R.tableauBasis.coord (R.addPlanes S) (D.j u) =
      z * R.tableauBasis.coord (R.addPlanes (complementaryColumn S hm)) (D.j u) := by
  have h := middleHodge_coord hm S (R.remainingColumn (D.j u))
  rw [D.signed, map_smul, smul_eq_mul] at h
  simp only [remainingColumn, LinearMap.comp_apply, realColumn_coord] at h
  exact h.symm

/-- The adjoints of the coefficient maps give the spanning harmonic
vectors used in compact restriction. Rotation weights and parities
are obtained from the exterior action. -/
theorem harmonic_columns [FiniteDimensional ℂ U]
    (H : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hs : H.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < (H v v).re)
    (hrot : ∀ i x y, H (δ (φ (F.torus i)) x) y = H x (δ (φ (F.torus i)) y))
    (hsign : ∀ s x y, H (δ (φ (F.sign s)) x) y = H x (δ (φ (F.sign s)) y)) :
    ∃ C : HarmonicColumns F (δ.comp φ) (conj z),
      ∀ u, D.j u = ∑ t, H (C.vector t) u • R.tableauBasis t := by
  obtain ⟨y, hy, hcoeff⟩ := coefficient_vectors (V := R.ColumnSpace R.odd.card) (ι := R.Tableau) H hs hp R.tableauBasis D.j.toLinearMap (fun _ _ h ↦ D.injective h)
  refine ⟨⟨y, hy, ?_, ?_, ?_⟩, ?_⟩
  · intro i t
    have h := coefficient_action (V := R.ColumnSpace R.odd.card) (ι := R.Tableau) H hp R.tableauBasis D.j.toLinearMap y hcoeff
      _ _ (fun t ↦ (2 : ℂ) ^ t.planeWeight i) (hrot i)
      (tableau_eigenvalue ρ _ i (D.planes i)) (D.j.isIntertwining _ _ (φ (F.torus i))) t
    simpa only [MonoidHom.comp_apply, map_zpow₀, map_ofNat] using h
  · intro S s
    have h := coefficient_action (V := R.ColumnSpace R.odd.card) (ι := R.Tableau) H hp R.tableauBasis D.j.toLinearMap y hcoeff
      _ _ (tableauSign s) (hsign s) (tableau_sign ρ _ s (D.lines s))
      (D.j.isIntertwining _ _ (φ (F.sign s))) (R.addPlanes S)
    simpa only [MonoidHom.comp_apply, tableauSign_planes, axisCharacterScalar,
      map_intCast] using h
  · intro hm S
    apply positive_form_ext H hp
    intro v
    have hreal : conj (middleHodgeCoefficient hm S) = middleHodgeCoefficient hm S := by
      rw [middleHodgeCoefficient_sign, map_intCast]
    rw [map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, LinearMap.smul_apply,
      hcoeff, hcoeff, smul_eq_mul, smul_eq_mul, hreal, starRingEnd_self_apply]
    exact D.signed_entry hm S v
  · intro u
    change D.j u = ∑ t, H (y t) u • R.tableauBasis t
    simp only [hcoeff, Basis.coord_apply]
    exact (R.tableauBasis.sum_repr _).symm

end HarmonicInclusion
end IntegralDatum
end ClassicalFPP.SectionSix

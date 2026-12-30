import ClassicalFPP.SectionSixVolumeCoordinate
import ClassicalFPP.SectionSixColumnSemisimple

/-! The determinant of the compact defining action. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

open ClassicalFPP.RationalComodule
variable {A K V : Type} [CommRing A] [HopfAlgebra ℝ A] [Group K]
  [AddCommGroup V] [Module ℂ V]
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv)
local notation "Aℂ" => ℂ ⊗[ℝ] A
local notation "Pts" => WithConv ((Aℂ) →ₐ[ℂ] ℂ)

include hs in
theorem regular_constant {f : (Pts) → V} {v : V}
    (hf : HasRegularDifferential (MonoidHom.id (Pts)) 0 f 0)
    (he : ∀ k, f (κ k) = v) (q : Pts) : f q = v := by
  obtain ⟨x, hx, _⟩ := hf
  obtain ⟨y, hy, _⟩ := HasRegularDifferential.constant (K := Pts) (C := Aℂ) (MonoidHom.id (Pts)) 0 v
  have hz : x = y := tensor_eq_of_separatingPoints _ hs (x := x) (y := y)
    (fun k ↦ (hx (κ k)).trans ((he k).trans (hy (κ k)).symm))
  subst y
  exact (hx q).symm.trans (hy q)

namespace IntegralDatum
variable {R : IntegralDatum} (Z : RationalRepresentation A R.SmallSpace)
attribute [local instance] IntegralDatum.axisOrder

local notation "act" => pointRepresentation (B := Aℂ) (V := R.SmallSpace) Z
variable (hq : ∀ k x y, R.smallForm (pointRepresentation (B := ℂ ⊗[ℝ] A)
  (V := R.SmallSpace) Z (κ k) x) (pointRepresentation (B := ℂ ⊗[ℝ] A)
  (V := R.SmallSpace) Z (κ k) y) = R.smallForm x y)

include hs hq in
theorem small_form_at_points (q : Pts) (x y : R.SmallSpace) :
    R.smallForm ((act) q x) ((act) q y) = R.smallForm x y := by
  have h := orbit_zero (K := Pts) (C := Aℂ) (V := R.SmallSpace) (ρ := act)
    (MonoidHom.id (Pts)) Z (fun _ ↦ rfl)
  have hf := ((h x).tensor (h y)).map (TensorProduct.lift R.smallForm)
  simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero,
    TensorProduct.lift.tmul] at hf
  exact regular_constant κ hs hf (fun k ↦ hq k x y) q

variable [TopologicalSpace K] [PreconnectedSpace K]
  (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)

include hs hc hq in
/-- Connectedness removes the second possible value of the determinant.
The top exterior pairing is nonzero in the isotropic basis as well. -/
theorem small_det_at_points (q : Pts) : ((act) q).det = 1 := by
  let n := Fintype.card R.Axis
  let S : Set.powersetCard R.Axis n := ⟨Finset.univ, Finset.card_univ⟩
  let b := axisExteriorBasis (I := R.Axis) n
  let x := b S
  let y := exteriorPower.map n R.exchange x
  have hz : polarPair R.smallForm n x y = 1 := by
    exact (R.polar_coordinate S x).trans (by simp [b, x, Basis.coord_apply])
  have ht (p : Pts) : exteriorPower.map n ((act) p) = ((act) p).det • LinearMap.id := by
    have hm : finrank ℂ R.SmallSpace = n := finrank_fintype_fun_eq_card ℂ
    rw [← hm]
    exact topExteriorMap_eq_det _
  let d := fun k ↦ ((act) (κ k)).det
  have hd (k) : d k = 1 ∨ d k = -1 := by
    have h := polarPair_invariant R.smallForm ((act) (κ k)) (hq k) x y
    simp only [ht, LinearMap.smul_apply, LinearMap.id_apply, map_smul, hz, smul_eq_mul, mul_one] at h
    exact sq_eq_one_iff.mp (by rw [sq]; exact h)
  letI := Z
  let a : Aℂ := (TauCeti.Comodule.coefficientMatrix (C := Aℂ) (Module.finBasis ℂ R.SmallSpace)).det
  have he (p : Pts) : ((act) p).det = p.ofConv a := det_atPoint p.ofConv Z
  have hc' : Continuous d := (hc a).congr fun k ↦ (he (κ k)).symm
  have hfin : (Set.range d).Finite := by
    apply ((Set.finite_singleton (-1 : ℂ)).insert 1).subset
    rintro _ ⟨k, rfl⟩
    exact hd k
  have hh := (isPreconnected_range hc').isDiscrete_iff_subsingleton.mp hfin.isDiscrete
  have h1 : d 1 = 1 := by simp [d]
  have ha : a = 1 := by
    apply hs
    intro k
    rw [map_one, ← he]
    exact (hh (Set.mem_range_self k) (Set.mem_range_self 1)).trans h1
  rw [he, ha, map_one]

end IntegralDatum
end ClassicalFPP.SectionSix

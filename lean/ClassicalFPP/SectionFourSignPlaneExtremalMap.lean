import ClassicalFPP.SectionFourSignPlaneExtremalCoaction

/-! Maps from the extremal compact summand of the discrete-plane tensor. -/

noncomputable section

open Module Matrix ClassicalFPP.SectionFour.RealPlane TauCeti.Comodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

variable {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [Fintype I] [DecidableEq I]
  {P : GKCoordinates B g} [P.Presentation] {X : Representations P}
  {plane : I → g →ₗ⁅ℂ⁆ planeLie}
  {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {χ : GroupLike ℂ B}
  {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

private def ε (u : I → Bool) : ℂ := ∏ i, if u i then 1 else -1

omit [DecidableEq I] in
private theorem ε_mul_self (u : I → Bool) : ε u * ε u = 1 := by
  unfold ε
  rw [← Finset.prod_mul_distrib]
  have h (i : I) : (if u i then (1 : ℂ) else -1) * (if u i then 1 else -1) = 1 := by
    cases u i <;> simp
  simp only [h, Finset.prod_const_one]

omit [DecidableEq I] in
private theorem ε_ne_zero (u : I → Bool) : ε u ≠ 0 :=
  fun hu ↦ one_ne_zero ((ε_mul_self u).symm.trans (by rw [hu, zero_mul]))

private theorem oriented_eq
    (Z : DiscretePlaneTensorRealization X (fun _ ↦ 2) plane compact χ) (u : I → Bool) :
    Z.orientedExtremalVector u = ε u • Z.basis (fun i ↦ (u i, 0)) := rfl

/-- The linear map with the prescribed values on oriented extremal
vectors and value zero on all positive radial degrees. -/
def extremalLinearMap
    (Z : DiscretePlaneTensorRealization X (fun _ ↦ 2) plane compact χ)
    (z : (I → Bool) → Y) : X.V →ₗ[ℂ] Y :=
  ∑ u, ε u • ((LinearMap.toSpanSingleton ℂ Y (z u)).comp (Z.basis.coord (fun i ↦ (u i, 0))))

private theorem extremalLinearMap_basis_extremal
    (Z : DiscretePlaneTensorRealization X (fun _ ↦ 2) plane compact χ)
    (z : (I → Bool) → Y) (u : I → Bool) :
    Z.extremalLinearMap z (Z.basis (fun i ↦ (u i, 0))) = ε u • z u := by
  classical
  rw [extremalLinearMap, LinearMap.sum_apply, Finset.sum_eq_single u]
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_same, LinearMap.toSpanSingleton_apply, one_smul]
  · intro v _ h
    have hne : (fun i ↦ (u i, (0 : ℕ))) ≠ (fun i ↦ (v i, (0 : ℕ))) :=
      fun e ↦ h ((congrArg (fun f : I → Bool × ℕ ↦ Prod.fst ∘ f) e).symm)
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, hne, if_false, LinearMap.toSpanSingleton_apply, zero_smul, smul_zero]
  · simp

theorem extremalLinearMap_orientedExtremalVector
    (Z : DiscretePlaneTensorRealization X (fun _ ↦ 2) plane compact χ)
    (z : (I → Bool) → Y) (u : I → Bool) :
    Z.extremalLinearMap z (Z.orientedExtremalVector u) = z u := by
  rw [oriented_eq, map_smul, extremalLinearMap_basis_extremal, smul_smul, ε_mul_self, one_smul]

private theorem extremalLinearMap_basis_nonextremal
    (Z : DiscretePlaneTensorRealization X (fun _ ↦ 2) plane compact χ)
    (z : (I → Bool) → Y) (w : I → Bool × ℕ) (hw : ∃ i, (w i).2 ≠ 0) :
    Z.extremalLinearMap z (Z.basis w) = 0 := by
  classical
  obtain ⟨i, hi⟩ := hw
  rw [extremalLinearMap, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro u _
  have hne : w ≠ (fun i ↦ (u i, (0 : ℕ))) :=
    fun e ↦ hi (congrArg (fun f : I → Bool × ℕ ↦ (f i).2) e)
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, hne, if_false, LinearMap.toSpanSingleton_apply, zero_smul, smul_zero]

/-- If a family transforms by the oriented extremal matrix coefficients,
the linear map which sends the oriented extremal vectors to that family
is a compact intertwiner. -/
theorem extremalLinearMap_colinear
    (Z : DiscretePlaneTensorRealization X (fun _ ↦ 2) plane compact χ)
    (z : (I → Bool) → Y) (d : TauCeti.Comodule ℂ B Y)
    (hz : ∀ u, d.coact (z u) = ∑ t : I → Bool, z t ⊗ₜ[ℂ]
      ((χ : B) * ∏ i, compact i
        (planeOrthogonalGenericMatrix.det * planeOrthogonalPowerCoefficient 2 (t i) (u i)))) :
    (Z.extremalLinearMap z).rTensor B ∘ₗ X.coact = d.coact ∘ₗ Z.extremalLinearMap z := by
  classical
  let L := Z.extremalLinearMap z
  have h (u : I → Bool) :
      (L.rTensor B ∘ₗ X.coact) (Z.orientedExtremalVector u) =
        (d.coact ∘ₗ L) (Z.orientedExtremalVector u) := by
    change L.rTensor B (X.coact (Z.orientedExtremalVector u)) = d.coact (L (Z.orientedExtremalVector u))
    rw [Z.orientedExtremalVector_coact, map_sum, Z.extremalLinearMap_orientedExtremalVector, hz]
    simp only [LinearMap.rTensor_tmul, L, Z.extremalLinearMap_orientedExtremalVector]
  apply Z.basis.ext
  intro w
  by_cases hw : ∀ i, (w i).2 = 0
  · let u : I → Bool := fun i ↦ (w i).1
    have he : w = fun i ↦ (u i, 0) := funext fun i ↦ Prod.ext rfl (hw i)
    have hu := h u
    rw [oriented_eq, ← he, map_smul, map_smul] at hu
    exact (smul_right_injective (Y ⊗[ℂ] B) (ε_ne_zero u)) hu
  · push Not at hw
    change L.rTensor B (X.coact (Z.basis w)) = d.coact (L (Z.basis w))
    rw [Z.coaction, map_sum, Z.extremalLinearMap_basis_nonextremal z w hw, map_zero]
    apply Finset.sum_eq_zero
    intro t _
    rw [LinearMap.rTensor_tmul]
    change Z.extremalLinearMap z (Z.basis (fun i ↦ (t i, (w i).2))) ⊗ₜ[ℂ] _ = 0
    exact (congrArg (fun y : Y ↦ y ⊗ₜ[ℂ] _)
      (Z.extremalLinearMap_basis_nonextremal z (fun i ↦ (t i, (w i).2)) hw)).trans
      (TensorProduct.zero_tmul _ _)

end ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

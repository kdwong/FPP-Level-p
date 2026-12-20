import ClassicalFPP.RationalExteriorPower
import ClassicalFPP.InjectiveCorestriction
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Expansion of the coaction of a decomposable exterior vector. -/

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.RationalComodule

section Exterior

variable {B W : Type*} [CommRing B] [Bialgebra ℂ B] [AddCommGroup W] [Module ℂ W]

private theorem orderedExteriorTensorProduct {k : ℕ} (v : Fin k → W) (c : Fin k → B) :
    (List.ofFn fun i ↦ ExteriorAlgebra.ι ℂ (v i) ⊗ₜ[ℂ] c i).prod =
      ExteriorAlgebra.ιMulti ℂ k v ⊗ₜ[ℂ] ∏ i, c i := by
  induction k with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply, Algebra.TensorProduct.one_def]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ExteriorAlgebra.ιMulti_succ_apply, Fin.prod_univ_succ]
    have ht := ih (fun i ↦ v i.succ) (fun i ↦ c i.succ)
    rw [ht, Algebra.TensorProduct.tmul_mul_tmul]
    rfl

/-- Expanding the coaction on every entry of a wedge gives the sum
over the choices of one coefficient from each entry, with the entries
wedged in their original order. -/
theorem exteriorPowerComodule_ιMulti_of_coefficient_sum
    {k : ℕ} {I : Fin k → Type*} [∀ i, Fintype (I i)]
    (d : TauCeti.Comodule ℂ B W) (v : Fin k → W)
    (w : ∀ i, I i → W) (c : ∀ i, I i → B)
    (h : ∀ i, d.coact (v i) = ∑ j, w i j ⊗ₜ[ℂ] c i j) :
    (exteriorPowerComodule d k).coact (exteriorPower.ιMulti ℂ k v) =
      ∑ j : ∀ i, I i, exteriorPower.ιMulti ℂ k (fun i ↦ w i (j i)) ⊗ₜ[ℂ] ∏ i, c i (j i) := by
  classical
  apply Module.Flat.rTensor_preserves_injective_linearMap
    (M := B) (⋀[ℂ]^k W).subtype Subtype.val_injective
  rw [exteriorPowerComodule_inclusion, exteriorPower.ιMulti_apply_coe, map_sum]
  simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply, exteriorPower.ιMulti_apply_coe]
  have hc (i : Fin k) : exteriorAlgebraCoact d (ExteriorAlgebra.ι ℂ (v i)) =
      ∑ j, ExteriorAlgebra.ι ℂ (w i j) ⊗ₜ[ℂ] c i j := by
    rw [exteriorAlgebraCoact_ι, h i, map_sum]
    simp only [LinearMap.rTensor_tmul]
  rw [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  have he : (fun i ↦ exteriorAlgebraCoact d (ExteriorAlgebra.ι ℂ (v i))) =
      (fun i ↦ ∑ j, ExteriorAlgebra.ι ℂ (w i j) ⊗ₜ[ℂ] c i j) := funext hc
  simp only [Function.comp_def, he]
  change MultilinearMap.mkPiAlgebraFin ℂ k (ExteriorAlgebra ℂ W ⊗[ℂ] B)
    (fun i ↦ ∑ j, ExteriorAlgebra.ι ℂ (w i j) ⊗ₜ[ℂ] c i j) = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact orderedExteriorTensorProduct (fun i ↦ w i (j i)) (fun i ↦ c i (j i))

/-- If distinct possible coefficients from each vector have zero product, the
two copies of the exterior vector transform with identical choices.
The fixed exterior factor contributes its given character. -/
theorem exteriorTensor_diagonal_coaction
    {m k : ℕ} {I : Fin m → Type*} [∀ i, Fintype (I i)]
    (d : TauCeti.Comodule ℂ B W) (w : ∀ i, I i → W) (c : ∀ i, I i → B)
    (u : ∀ i, I i)
    (h : ∀ i, d.coact (w i (u i)) = ∑ t, w i t ⊗ₜ[ℂ] c i t)
    (hzero : ∀ i t r, t ≠ r → c i t * c i r = 0)
    (y : ⋀[ℂ]^k W) (χ : B) (hy : (exteriorPowerComodule d k).coact y = y ⊗ₜ[ℂ] χ)
    :
    letI := exteriorPowerComodule d (m + k)
    letI := exteriorPowerComodule d m
    let x (t : ∀ i, I i) := exteriorPower.ιMulti ℂ m (fun i ↦ w i (t i))
    let z (t : ∀ i, I i) := wedgeProduct (x t) y ⊗ₜ[ℂ] x t
    (tensor ℂ B (⋀[ℂ]^(m + k) W) (⋀[ℂ]^m W)).coact (z u) =
      ∑ t, z t ⊗ₜ[ℂ] (χ * ∏ i, c i (t i) ^ 2) := by
  classical
  intro x z
  let _ := exteriorPowerComodule d (m + k)
  let _ := exteriorPowerComodule d m
  let p (t : ∀ i, I i) := ∏ i, c i (t i)
  have hx : (exteriorPowerComodule d m).coact (x u) = ∑ t, x t ⊗ₜ[ℂ] p t :=
    exteriorPowerComodule_ιMulti_of_coefficient_sum d (fun i ↦ w i (u i)) w c h
  have hxy : (exteriorPowerComodule d (m + k)).coact (wedgeProduct (x u) y) =
      ∑ t, wedgeProduct (x t) y ⊗ₜ[ℂ] (p t * χ) := by
    let _ := exteriorPowerComodule d k
    let M : (⋀[ℂ]^m W) ⊗[ℂ] (⋀[ℂ]^k W) →ₗ[ℂ] (⋀[ℂ]^(m + k) W) :=
      TensorProduct.lift wedgeProduct
    have hw := LinearMap.congr_fun (wedgeProduct_colinear d m k) (x u ⊗ₜ[ℂ] y)
    have he : M.rTensor B
        (tensorCombine (((exteriorPowerComodule d m).coact (x u)) ⊗ₜ[ℂ]
          ((exteriorPowerComodule d k).coact y))) =
        (exteriorPowerComodule d (m + k)).coact (wedgeProduct (x u) y) := by
      simpa only [M, LinearMap.comp_apply, tensor_coact, tensorCoact_tmul,
        TensorProduct.lift.tmul] using hw
    rw [← he, hx, hy, TensorProduct.sum_tmul, map_sum, map_sum]
    simp only [tensorCombine_tmul_tmul, LinearMap.rTensor_tmul, M, TensorProduct.lift.tmul]
  change tensorCombine
    ((exteriorPowerComodule d (m + k)).coact (wedgeProduct (x u) y) ⊗ₜ[ℂ]
      (exteriorPowerComodule d m).coact (x u)) = _
  rw [hxy, hx, TensorProduct.sum_tmul, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [TensorProduct.tmul_sum, map_sum, Finset.sum_eq_single t]
  · rw [tensorCombine_tmul_tmul]
    change z t ⊗ₜ[ℂ] ((p t * χ) * p t) = _
    rw [mul_comm (p t) χ, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [pow_two]
  · intro r _ hr
    have hpr : p t * p r = 0 := by
      have hi : ∃ i, t i ≠ r i := by
        by_contra! H
        exact hr (funext H).symm
      obtain ⟨i, hi⟩ := hi
      change (∏ i, c i (t i)) * (∏ i, c i (r i)) = 0
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero i (t i) (r i) hi)
    rw [tensorCombine_tmul_tmul, mul_comm (p t) χ, mul_assoc, hpr, mul_zero, TensorProduct.tmul_zero]
  · simp

end Exterior

variable {B W : Type*} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup W] [Module ℂ W]

/-- Extension of coefficients along a bialgebra morphism commutes with the
exterior-power coaction. -/
theorem corestrict_exteriorPower_eq {D : Type*} [CommRing D] [HopfAlgebra ℂ D]
    (f : B →ₐc[ℂ] D) (d : TauCeti.Comodule ℂ B W) (m : ℕ) :
    corestrictRationalComodule f.toCoalgHom (exteriorPowerComodule d m) =
      exteriorPowerComodule (corestrictRationalComodule f.toCoalgHom d) m := by
  let E := ExteriorAlgebra ℂ W
  let e := ExteriorAlgebra.ι ℂ (M := W)
  let d' := corestrictRationalComodule f.toCoalgHom d
  have halg : (Algebra.TensorProduct.map (.id ℂ E) f.toAlgHom).comp (exteriorAlgebraCoact d) =
      exteriorAlgebraCoact d' := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change (Algebra.TensorProduct.map (.id ℂ E) f.toAlgHom) (exteriorAlgebraCoact d (e v)) =
      exteriorAlgebraCoact d' (e v)
    rw [exteriorAlgebraCoact_ι, exteriorAlgebraCoact_ι]
    change TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap
      (e.rTensor B (d.coact v)) =
      e.rTensor D (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (d.coact v))
    simp only [LinearMap.rTensor_def, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
  apply TauCeti.Comodule.ext
  apply LinearMap.ext
  intro v
  apply Module.Flat.rTensor_preserves_injective_linearMap
    (M := D) (⋀[ℂ]^m W).subtype Subtype.val_injective
  change (⋀[ℂ]^m W).subtype.rTensor D
    (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap ((exteriorPowerComodule d m).coact v)) =
    (⋀[ℂ]^m W).subtype.rTensor D ((exteriorPowerComodule d' m).coact v)
  rw [exteriorPowerComodule_inclusion]
  have hmap (x : (⋀[ℂ]^m W) ⊗[ℂ] B) :
      (⋀[ℂ]^m W).subtype.rTensor D (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap x) =
      TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap ((⋀[ℂ]^m W).subtype.rTensor B x) := by
    simp only [LinearMap.rTensor_def, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
  rw [hmap, exteriorPowerComodule_inclusion]
  exact DFunLike.congr_fun halg (v : E)

end ClassicalFPP.RationalComodule

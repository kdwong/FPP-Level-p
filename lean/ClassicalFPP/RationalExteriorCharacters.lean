import ClassicalFPP.RationalExteriorPower
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict

/-! Characters of decomposable vectors in rational exterior powers. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B W : Type*} [CommRing B] [Bialgebra ℂ B] [AddCommGroup W] [Module ℂ W]

/-- The character of a wedge of character vectors is their product. -/
theorem exteriorAlgebraCoact_ιMulti_of_character (d : TauCeti.Comodule ℂ B W)
    (k : ℕ) (v : Fin k → W) (c : Fin k → B)
    (hv : ∀ i, d.coact (v i) = v i ⊗ₜ[ℂ] c i) :
    exteriorAlgebraCoact d (ExteriorAlgebra.ιMulti ℂ k v) =
      ExteriorAlgebra.ιMulti ℂ k v ⊗ₜ[ℂ] ∏ i, c i := by
  induction k with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply, Algebra.TensorProduct.one_def]
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, exteriorAlgebraCoact_ι,
      hv 0, LinearMap.rTensor_tmul,
      ih (Matrix.vecTail v) (Matrix.vecTail c) (fun i ↦ hv i.succ),
      Algebra.TensorProduct.tmul_mul_tmul, Fin.prod_univ_succ]
    rfl

/-- The homogeneous exterior coaction retains the same product character. -/
theorem exteriorPowerComodule_ιMulti_of_character (d : TauCeti.Comodule ℂ B W)
    (k : ℕ) (v : Fin k → W) (c : Fin k → B)
    (hv : ∀ i, d.coact (v i) = v i ⊗ₜ[ℂ] c i) :
    (exteriorPowerComodule d k).coact (exteriorPower.ιMulti ℂ k v) =
      exteriorPower.ιMulti ℂ k v ⊗ₜ[ℂ] ∏ i, c i := by
  apply Module.Flat.rTensor_preserves_injective_linearMap
    (M := B) (⋀[ℂ]^k W).subtype Subtype.val_injective
  rw [exteriorPowerComodule_inclusion, LinearMap.rTensor_tmul,
    Submodule.subtype_apply, exteriorPower.ιMulti_apply_coe]
  exact exteriorAlgebraCoact_ιMulti_of_character d k v c hv

variable {C : Type*} [CommRing C] [Bialgebra ℂ C]

/-- Restriction of rational representations commutes with the exterior algebra. -/
theorem exteriorAlgebraCoact_corestrict (φ : B →ₐc[ℂ] C)
    (d : TauCeti.Comodule ℂ B W) :
    letI := d
    (Algebra.TensorProduct.map (.id ℂ (ExteriorAlgebra ℂ W)) φ.toAlgHom).comp
      (exteriorAlgebraCoact d) =
        exteriorAlgebraCoact (TauCeti.Comodule.Corestrict φ.toCoalgHom) := by
  letI := d
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro w
  change (Algebra.TensorProduct.map (.id ℂ (ExteriorAlgebra ℂ W)) φ.toAlgHom)
      (exteriorAlgebraCoact d (ExteriorAlgebra.ι ℂ w)) =
        exteriorAlgebraCoact (TauCeti.Comodule.Corestrict φ.toCoalgHom) (ExteriorAlgebra.ι ℂ w)
  rw [exteriorAlgebraCoact_ι, exteriorAlgebraCoact_ι]
  change TensorProduct.map LinearMap.id φ.toLinearMap
      ((ExteriorAlgebra.ι ℂ).rTensor B (d.coact w)) =
    (ExteriorAlgebra.ι ℂ).rTensor C
      (TensorProduct.map LinearMap.id φ.toLinearMap (d.coact w))
  simp only [LinearMap.rTensor_def, TensorProduct.map_map,
    LinearMap.id_comp, LinearMap.comp_id]

/-- Restriction of rational representations commutes with every homogeneous
exterior power, on the original vector space. -/
theorem exteriorPowerComodule_corestrict (φ : B →ₐc[ℂ] C)
    (d : TauCeti.Comodule ℂ B W) (k : ℕ) (x : ⋀[ℂ]^k W) :
    letI := d
    TensorProduct.map LinearMap.id φ.toLinearMap ((exteriorPowerComodule d k).coact x) =
      (exteriorPowerComodule (TauCeti.Comodule.Corestrict φ.toCoalgHom) k).coact x := by
  letI := d
  apply Module.Flat.rTensor_preserves_injective_linearMap
    (M := C) (⋀[ℂ]^k W).subtype Subtype.val_injective
  rw [exteriorPowerComodule_inclusion]
  have hn (z : (⋀[ℂ]^k W) ⊗[ℂ] B) :
      (⋀[ℂ]^k W).subtype.rTensor C (TensorProduct.map LinearMap.id φ.toLinearMap z) =
        TensorProduct.map LinearMap.id φ.toLinearMap ((⋀[ℂ]^k W).subtype.rTensor B z) := by
    simp only [LinearMap.rTensor_def, TensorProduct.map_map,
      LinearMap.id_comp, LinearMap.comp_id]
  rw [hn, exteriorPowerComodule_inclusion]
  exact DFunLike.congr_fun (exteriorAlgebraCoact_corestrict φ d) x.val

end ClassicalFPP.RationalComodule

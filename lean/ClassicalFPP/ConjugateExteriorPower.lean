import ClassicalFPP.ConjugateComodule
import ClassicalFPP.ExteriorVolumeDuality

noncomputable section

open scoped ComplexConjugate

namespace ClassicalFPP

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

set_option backward.isDefEq.respectTransparency false in
private def conjugateExteriorAlternatingMap (f : U →ₗ⋆[ℂ] V) (n : ℕ) :
    AlternatingMap ℂ U (ConjugateSpace (⋀[ℂ]^n V)) (Fin n) where
  toMultilinearMap :=
    { toFun := fun v ↦ ConjugateSpace.of (⋀[ℂ]^n V) (exteriorPower.ιMulti ℂ n (f ∘ v))
      map_update_add' := by
        intro _ v i x y
        change ConjugateSpace.of (⋀[ℂ]^n V) (exteriorPower.ιMulti ℂ n (f ∘ Function.update v i (x + y))) =
          ConjugateSpace.of (⋀[ℂ]^n V) (exteriorPower.ιMulti ℂ n (f ∘ Function.update v i x)) +
            ConjugateSpace.of (⋀[ℂ]^n V) (exteriorPower.ιMulti ℂ n (f ∘ Function.update v i y))
        rw [Function.comp_update, Function.comp_update, Function.comp_update, f.map_add,
          AlternatingMap.map_update_add, map_add]
      map_update_smul' := by
        intro _ v i a x
        change ConjugateSpace.of (⋀[ℂ]^n V) (exteriorPower.ιMulti ℂ n (f ∘ Function.update v i (a • x))) =
          a • ConjugateSpace.of (⋀[ℂ]^n V) (exteriorPower.ιMulti ℂ n (f ∘ Function.update v i x))
        rw [Function.comp_update, Function.comp_update, f.map_smulₛₗ, AlternatingMap.map_update_smul,
          (ConjugateSpace.of (⋀[ℂ]^n V)).map_smulₛₗ, Complex.conj_conj] }
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    change ConjugateSpace.of (⋀[ℂ]^n V) (exteriorPower.ιMulti ℂ n (f ∘ v)) = 0
    rw [(exteriorPower.ιMulti ℂ n).map_eq_zero_of_eq (f ∘ v) (congrArg f hv) hij, map_zero]

/-- A conjugate-linear map induces the actual conjugate-linear map on exterior powers. -/
def conjugateExteriorMap (f : U →ₗ⋆[ℂ] V) (n : ℕ) :
    (⋀[ℂ]^n U) →ₗ⋆[ℂ] (⋀[ℂ]^n V) :=
  LinearMap.comp (ConjugateSpace.of (⋀[ℂ]^n V)).symm.toLinearMap
    (exteriorPower.alternatingMapLinearEquiv (conjugateExteriorAlternatingMap f n))

@[simp] theorem conjugateExteriorMap_ιMulti (f : U →ₗ⋆[ℂ] V) (n : ℕ) (v : Fin n → U) :
    conjugateExteriorMap f n (exteriorPower.ιMulti ℂ n v) = exteriorPower.ιMulti ℂ n (f ∘ v) := by
  rw [conjugateExteriorMap, LinearMap.comp_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact (ConjugateSpace.of (⋀[ℂ]^n V)).symm_apply_apply _

/-- Two conjugate-linear exterior maps compose to the exterior map of their linear composite. -/
theorem conjugateExteriorMap_comp (f : U →ₗ⋆[ℂ] V) (g : V →ₗ⋆[ℂ] W) (n : ℕ) :
    (conjugateExteriorMap g n).comp (conjugateExteriorMap f n) = exteriorPower.map n (g.comp f) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    conjugateExteriorMap_ιMulti, exteriorPower.map_apply_ιMulti]
  rfl

/-- Conjugate-linear isomorphisms induce conjugate-linear exterior isomorphisms. -/
def conjugateExteriorEquiv (e : U ≃ₛₗ[starRingEnd ℂ] V) (n : ℕ) :
    (⋀[ℂ]^n U) ≃ₛₗ[starRingEnd ℂ] (⋀[ℂ]^n V) where
  toFun := conjugateExteriorMap e.toLinearMap n
  invFun := conjugateExteriorMap e.symm.toLinearMap n
  left_inv x := by
    have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := LinearMap.ext e.symm_apply_apply
    have h := LinearMap.congr_fun (conjugateExteriorMap_comp e.toLinearMap e.symm.toLinearMap n) x
    rw [he, exteriorPower.map_id] at h
    exact h
  right_inv x := by
    have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := LinearMap.ext e.apply_symm_apply
    have h := LinearMap.congr_fun (conjugateExteriorMap_comp e.symm.toLinearMap e.toLinearMap n) x
    rw [he, exteriorPower.map_id] at h
    exact h
  map_add' := (conjugateExteriorMap e.toLinearMap n).map_add
  map_smul' := (conjugateExteriorMap e.toLinearMap n).map_smulₛₗ

@[simp] theorem conjugateExteriorEquiv_ιMulti (e : U ≃ₛₗ[starRingEnd ℂ] V)
    (n : ℕ) (v : Fin n → U) :
    conjugateExteriorEquiv e n (exteriorPower.ιMulti ℂ n v) = exteriorPower.ιMulti ℂ n (e ∘ v) :=
  conjugateExteriorMap_ιMulti e.toLinearMap n v

end ClassicalFPP

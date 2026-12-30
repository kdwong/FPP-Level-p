import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrization

/-! A linear equivalence induces an equivalence of symmetric powers. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The map on symmetric powers induced by a linear map. -/
def symmetricPowerLinearMap (f : V →ₗ[ℂ] W) (k : ℕ) :
    Sym[ℂ]^k V →ₗ[ℂ] Sym[ℂ]^k W :=
  (existsUnique_symmetricPower_lift
    ((SymmetricPower.tprod ℂ).compLinearMap (fun _ : Fin k ↦ f))
    (fun e v ↦ SymmetricPower.tprod_equiv e (f ∘ v))).choose

@[simp] theorem symmetricPowerLinearMap_tprod (f : V →ₗ[ℂ] W) (k : ℕ)
    (v : Fin k → V) :
    symmetricPowerLinearMap f k (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (f ∘ v) :=
  (existsUnique_symmetricPower_lift
    ((SymmetricPower.tprod ℂ).compLinearMap (fun _ : Fin k ↦ f))
    (fun e v ↦ SymmetricPower.tprod_equiv e (f ∘ v))).choose_spec.1 v

/-- Applying a prescribed linear equivalence in every symmetric factor. -/
def symmetricPowerLinearEquiv (e : V ≃ₗ[ℂ] W) (k : ℕ) :
    Sym[ℂ]^k V ≃ₗ[ℂ] Sym[ℂ]^k W :=
  LinearEquiv.ofLinear (symmetricPowerLinearMap e.toLinearMap k)
    (symmetricPowerLinearMap e.symm.toLinearMap k)
    (by
      apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin k) W)
      intro v
      simp only [LinearMap.comp_apply, symmetricPowerLinearMap_tprod,
        LinearMap.id_apply]
      congr 1
      funext i
      exact e.apply_symm_apply (v i))
    (by
      apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin k) V)
      intro v
      simp only [LinearMap.comp_apply, symmetricPowerLinearMap_tprod,
        LinearMap.id_apply]
      congr 1
      funext i
      exact e.symm_apply_apply (v i))

@[simp] theorem symmetricPowerLinearEquiv_tprod (e : V ≃ₗ[ℂ] W) (k : ℕ)
    (v : Fin k → V) :
    symmetricPowerLinearEquiv e k (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (e ∘ v) :=
  symmetricPowerLinearMap_tprod e.toLinearMap k v

end ClassicalFPP

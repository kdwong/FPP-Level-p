import SharedGK.Modules.Basic
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Representation
open scoped TensorProduct

namespace ClassicalFPP.CompactSections

private local instance coinducedPartAddCommGroup
    {C K V : Type*} [Group C] [Group K] [AddCommGroup V] [Module ℂ V]
    (i : C →* K) (ρ : Representation ℂ C V) (S : Subrepresentation (coind i ρ)) :
    AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule

variable {C K V X : Type*} [Group C] [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  (i : C →* K) (ρ : Representation ℂ C V) (S : Subrepresentation (coind i ρ))

/-- Compact covariance determines every value from evaluation at the identity. -/
theorem covariantAction_ext (α : K → X → X)
    (F G : X →ₗ[ℂ] Module.End ℂ S.toSubmodule)
    (hF : ∀ k x f, S.toRepresentation k (F x f) = F (α k x) (S.toRepresentation k f))
    (hG : ∀ k x f, S.toRepresentation k (G x f) = G (α k x) (S.toRepresentation k f))
    (h : ∀ x f, (F x f).val.val 1 = (G x f).val.val 1) : F = G := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext k
  have he (w : S.toSubmodule) : (S.toRepresentation k w).val.val 1 = w.val.val k := by
    change w.val.val (1 * k) = w.val.val k
    rw [one_mul]
  calc
    _ = (S.toRepresentation k (F x f)).val.val 1 := (he _).symm
    _ = (F (α k x) (S.toRepresentation k f)).val.val 1 := by rw [hF]
    _ = (G (α k x) (S.toRepresentation k f)).val.val 1 := h _ _
    _ = (S.toRepresentation k (G x f)).val.val 1 := by rw [hG]
    _ = _ := he _

variable {g p q : Type*} [AddCommGroup g] [Module ℝ g]
  [AddCommGroup p] [Module ℝ p] [AddCommGroup q] [Module ℝ q]

/-- The original real parabolic and compact tangent images suffice for uniqueness. -/
theorem covariantAction_ext_of_real_span (α : K → (ℂ ⊗[ℝ] g) → (ℂ ⊗[ℝ] g))
    (a : p →ₗ[ℝ] g) (b : q →ₗ[ℝ] g) (hspan : Function.Surjective (a.coprod b))
    (F G : (ℂ ⊗[ℝ] g) →ₗ[ℂ] Module.End ℂ S.toSubmodule)
    (hF : ∀ k x f, S.toRepresentation k (F x f) = F (α k x) (S.toRepresentation k f))
    (hG : ∀ k x f, S.toRepresentation k (G x f) = G (α k x) (S.toRepresentation k f))
    (ha : ∀ y f, (F (1 ⊗ₜ[ℝ] a y) f).val.val 1 = (G (1 ⊗ₜ[ℝ] a y) f).val.val 1)
    (hb : ∀ z f, (F (1 ⊗ₜ[ℝ] b z) f).val.val 1 = (G (1 ⊗ₜ[ℝ] b z) f).val.val 1) :
    F = G := by
  apply covariantAction_ext i ρ S α F G hF hG
  intro x f
  have hr (y : g) : (F (1 ⊗ₜ[ℝ] y) f).val.val 1 = (G (1 ⊗ₜ[ℝ] y) f).val.val 1 := by
    obtain ⟨⟨u, v⟩, huv⟩ := hspan y
    change a u + b v = y at huv
    rw [← huv, TensorProduct.tmul_add, map_add, map_add]
    change (F (1 ⊗ₜ[ℝ] a u) f).val.val 1 + (F (1 ⊗ₜ[ℝ] b v) f).val.val 1 = _
    rw [ha, hb]
    rfl
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply]
      change (F x f).val.val 1 + (F y f).val.val 1 = _
      rw [hx, hy]
      rfl
  | tmul c y =>
      have hs (T : (ℂ ⊗[ℝ] g) →ₗ[ℂ] Module.End ℂ S.toSubmodule) :
          (T (c ⊗ₜ[ℝ] y) f).val.val 1 = c • (T (1 ⊗ₜ[ℝ] y) f).val.val 1 := by
        have ht : c ⊗ₜ[ℝ] y = c • ((1 : ℂ) ⊗ₜ[ℝ] y) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [ht, map_smul, LinearMap.smul_apply]
        rfl
      rw [hs F, hs G, hr]

variable {N : Type*} [AddCommGroup N] [Module ℂ N]

/-- Affine evaluation on the two real tangent images determines affine dependence everywhere. -/
theorem covariantAction_affine_of_real_span (α : K → (ℂ ⊗[ℝ] g) → (ℂ ⊗[ℝ] g))
    (a : p →ₗ[ℝ] g) (b : q →ₗ[ℝ] g) (hspan : Function.Surjective (a.coprod b))
    (D : N → ((ℂ ⊗[ℝ] g) →ₗ[ℂ] Module.End ℂ S.toSubmodule))
    (hD : ∀ ν k x f, S.toRepresentation k (D ν x f) = D ν (α k x) (S.toRepresentation k f))
    (ha : ∀ (ν η : N) (z : ℂ) y f, (D (ν + z • η) (1 ⊗ₜ[ℝ] a y) f).val.val 1 =
      (D ν (1 ⊗ₜ[ℝ] a y) f).val.val 1 + z •
        ((D (ν + η) (1 ⊗ₜ[ℝ] a y) f).val.val 1 - (D ν (1 ⊗ₜ[ℝ] a y) f).val.val 1))
    (hb : ∀ (ν η : N) (z : ℂ) y f, (D (ν + z • η) (1 ⊗ₜ[ℝ] b y) f).val.val 1 =
      (D ν (1 ⊗ₜ[ℝ] b y) f).val.val 1 + z •
        ((D (ν + η) (1 ⊗ₜ[ℝ] b y) f).val.val 1 - (D ν (1 ⊗ₜ[ℝ] b y) f).val.val 1)) :
    ∀ (ν η : N) (z : ℂ), D (ν + z • η) = D ν + z • (D (ν + η) - D ν) := by
  intro ν η z
  apply covariantAction_ext_of_real_span i ρ S α a b hspan
    (D (ν + z • η)) (D ν + z • (D (ν + η) - D ν)) (hD _)
  · intro k x f
    change S.toRepresentation k (D ν x f + z • (D (ν + η) x f - D ν x f)) = _
    simp only [map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, hD]
  · exact ha ν η z
  · exact hb ν η z

end ClassicalFPP.CompactSections

import SharedGK.Modules.Basic
import AlgebraicFPP.DetectedTensorType
import AlgebraicFPP.CompactProjectionTest
import AlgebraicFPP.TransitionCoefficients

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical


variable {A₀ W E : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
local notation "A" => ℂ ⊗[ℝ] A₀

variable {U V Γ : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [Group Γ] {ρ : Representation ℂ Γ U} {π : Representation ℂ Γ V}

/-- When the multiplicity is one, replacing a nonzero embedding
by any other nonzero embedding preserves the test in (D4). -/
theorem direction_of_multiplicity_one
    (hm : Module.finrank ℂ (IntertwiningMap ρ π) = 1)
    (z : Module.Dual ℂ W) (f : V →ₗ[ℂ] E) (B : Module.End ℂ (W ⊗[ℂ] U))
    (j i : IntertwiningMap ρ π) (hi : i ≠ 0)
    (h : (scalarDirection z (f.comp j.toLinearMap)).comp B ≠ 0) :
    (scalarDirection z (f.comp i.toLinearMap)).comp B ≠ 0 := by
  obtain ⟨a,rfl⟩ := exists_smul_eq_of_finrank_eq_one hm hi j
  have he : scalarDirection z (f.comp (a • i).toLinearMap) =
      a • scalarDirection z (f.comp i.toLinearMap) := by
    apply TensorProduct.ext'
    intro x u
    rw [scalarDirection_tmul,LinearMap.smul_apply,scalarDirection_tmul]
    change z x • f (a • i u) = a • z x • f (i u)
    rw [map_smul,smul_comm]
  intro hz
  apply h
  rw [he,LinearMap.smul_comp,hz,smul_zero]

/-- Evaluation in the compact picture cannot kill a nonzero copy
of a compact type when the translates of evaluation separate vectors. -/
theorem evaluation_on_type_ne_zero
    (f : V →ₗ[ℂ] E) (hs : ∀ v, (∀ k, f (π k v) = 0) → v = 0)
    (j : IntertwiningMap ρ π) (hj : j ≠ 0) :
    f.comp j.toLinearMap ≠ 0 := by
  intro h
  apply hj
  ext u
  change j u = 0
  apply hs
  intro k
  have he : j (ρ k u) = π k (j u) := LinearMap.congr_fun (j.isIntertwining' k) u
  exact (congrArg f he.symm).trans (LinearMap.congr_fun h (ρ k u))

/-- For a nonzero split direction some constituent in the tensor
product satisfies (D4). The test does not select a predetermined type. -/
theorem direction_detects_type (K : CompactRealization A₀)
    (μ : CompactType A₀) (α : RationalRepresentation A₀ W)
    (z : Module.Dual ℂ W) (hz : z ≠ 0)
    (f : (Fin μ.dim → ℂ) →ₗ[ℂ] E) (hf : f ≠ 0) :
    ∃ τ : CompactType A₀, τ.Occurs (directionTensor μ.action α) ∧
      (scalarDirection z f).comp (projectType K τ (directionTensor α μ.action)) ≠ 0 := by
  have h : scalarDirection z f ≠ 0 := by
    intro he
    obtain ⟨x,hx⟩ := not_forall.mp (show ¬∀ x, z x = 0 from fun h ↦ hz (LinearMap.ext h))
    obtain ⟨u,hu⟩ := not_forall.mp (show ¬∀ x, f x = 0 from fun h ↦ hf (LinearMap.ext h))
    have he' := LinearMap.congr_fun he (x ⊗ₜ[ℂ] u)
    rw [scalarDirection_tmul,LinearMap.zero_apply] at he'
    exact smul_ne_zero hx hu he'
  obtain ⟨τ,hτ⟩ := exists_detecting_type K (directionTensor α μ.action) _ h
  exact ⟨τ,occurs_of_tensor_detection K μ τ α _ hτ,hτ⟩

end ClassicalFPP.SectionThree

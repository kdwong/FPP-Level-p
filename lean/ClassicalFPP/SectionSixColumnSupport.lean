import ClassicalFPP.SectionSixColumnTensor
import ClassicalFPP.SectionSixHarmonicAdjoint
import ClassicalFPP.SectionSixTypeProjections

/-! Compact transport of the first column and the isotypic decomposition. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open Module
variable {K : Type} [Group K]

namespace IntegralDatum.Column

variable {G U V : Type} [AddCommGroup G] [Module ℂ G] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  {R : IntegralDatum}
  (π : Representation ℂ K G) (δ : Representation ℂ K U)
  (y : R.Tableau → U)
  (H : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ)

variable {δ} {ρ : Representation ℂ K V} (e : δ.Equiv ρ)

/-- Transport the given positive compact form to a copy of the lowest type. -/
def transportedForm : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  (H.compl₂ e.symm.toLinearEquiv.toLinearMap).comp e.symm.toLinearEquiv.toLinearMap

theorem transportedForm_invariant
    (hi : ∀ k x y, H (δ k x) (δ k y) = H x y)
    (k : K) (x y : V) :
    transportedForm H e (ρ k x) (ρ k y) = transportedForm H e x y := by
  change H (e.symm (ρ k x)) (e.symm (ρ k y)) = H (e.symm x) (e.symm y)
  have he (v) : e.symm (ρ k v) = δ k (e.symm v) := e.symm.toIntertwiningMap.isIntertwining _ _ k v
  rw [he, he, hi]

theorem firstColumn_transport (x : V) :
    R.firstColumn (fun t ↦ e (y t)) (transportedForm H e) x =
      R.firstColumn y H (e.symm x) := by
  change R.realColumn (fun t ↦ H (e.toLinearEquiv.symm (e.toLinearEquiv (y t))) (e.symm x)) =
    R.realColumn (fun t ↦ H (y t) (e.symm x))
  simp only [LinearEquiv.symm_apply_apply]

include e in
theorem tensor_spectrum_transport
    {ι : Type} {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (τ : ∀ i, Representation ℂ K (W i))
    (hfull : (⨆ i, isotypic (τ i) (π.tprod δ)) = ⊤) :
    (⨆ i, isotypic (τ i) (π.tprod ρ)) = ⊤ := by
  let f := e.toIntertwiningMap.lTensor π
  have hs : Function.Surjective f := by
    intro d
    refine ⟨e.symm.toIntertwiningMap.lTensor π d, ?_⟩
    induction d using TensorProduct.induction_on with
    | zero => simp
    | add d' d'' h' h'' => simp only [map_add, h', h'']
    | tmul x v =>
      change x ⊗ₜ[ℂ] e.toLinearEquiv (e.toLinearEquiv.symm v) = _
      rw [LinearEquiv.apply_symm_apply]
  apply top_unique
  intro d _
  obtain ⟨v, rfl⟩ := hs d
  have hv : v ∈ ⨆ i, isotypic (τ i) (π.tprod δ) := by rw [hfull]; trivial
  exact Submodule.iSup_induction
    (motive := fun w ↦ f w ∈ ⨆ i, isotypic (τ i) (π.tprod ρ)) _ hv
    (fun i w hw ↦ (le_iSup (fun j ↦ isotypic (τ j) (π.tprod ρ)) i)
      (intertwiner_mem_isotypic (τ i) f hw)) (by simp)
    (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)

end IntegralDatum.Column
end ClassicalFPP.SectionSix

import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourPlaneInducedTransition

/-! Transport of nonvanishing through a one-dimensional multiplicity space. -/
noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {G U W V : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ G U} {σ : Representation ℂ G W} {π : Representation ℂ G V}

theorem nonzero_via_line (A : Module.End ℂ V)
    (J : σ.IntertwiningMap π) (hJ : J ≠ 0)
    (hf : finrank ℂ (σ.IntertwiningMap π) = 1)
    (z : ℂ) (hz : z ≠ 0) (hJz : A.comp J.toLinearMap = z • J.toLinearMap)
    (e : U ≃ₗ[ℂ] W) (he : ∀ g x, e (τ g x) = σ g (e x))
    (F : τ.IntertwiningMap π) (hF : F ≠ 0) :
    A.comp F.toLinearMap ≠ 0 := by
  let i : σ.IntertwiningMap τ := e.symm.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (by
      intro g x
      apply e.injective
      exact (e.apply_symm_apply _).trans
        ((congrArg (σ g) (e.apply_symm_apply x).symm).trans (he _ _).symm))
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' J hJ).mp hf (F.comp i)
  have heq (x : U) : F x = c • J (e x) := by
    have h := congrArg (fun M ↦ M (e x)) hc
    change c • J (e x) = F (e.symm (e x)) at h
    rwa [e.symm_apply_apply, eq_comm] at h
  intro ha
  apply hF
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply smul_right_injective V hz
  change z • F x = z • (0 : V)
  have h : A (F x) = 0 := LinearMap.congr_fun ha x
  have h' : A (J (e x)) = z • J (e x) := LinearMap.congr_fun hJz _
  rw [heq,map_smul,h',smul_comm] at h
  rw [heq,smul_zero,h]

#print axioms nonzero_via_line
end ClassicalFPP.SectionFour.RealPlane

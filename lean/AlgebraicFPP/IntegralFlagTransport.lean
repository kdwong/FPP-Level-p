import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixRankOne

/-! Transport of the two detecting families along the identifications of multiplicity spaces. -/

noncomputable section
open Module Filter Representation
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix.IntegralDatum
variable {R : IntegralDatum} {I : Finset (Fin R.f)} {M N : Type}
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

variable {K T : Type} [Group K] [AddCommGroup T] [Module ℂ T]
  {α : Representation ℂ K R.LargeSpace} {β : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K T} {n : ℕ}
  {S : Subrepresentation (α.tprod (R.columnRepresentation β n))}


variable {M' N' : Type} [AddCommGroup M'] [Module ℂ M'] [AddCommGroup N'] [Module ℂ N']
  {w : R.Wall I} {A : ℂ → M →ₗ[ℂ] N} {u : ℂ}

def Transition.conjugate (D : Transition w α β τ A u) (e : M ≃ₗ[ℂ] M') (f : N ≃ₗ[ℂ] N') :
    Transition w α β τ
      (fun z ↦ f.toLinearMap.comp ((A z).comp e.symm.toLinearMap)) u where
  ι := D.ι
  degree := D.degree
  fibre := D.fibre
  source i := (D.source i).comp e.symm.toLinearMap
  target i := (D.target i).comp f.symm.toLinearMap
  separate m h := e.symm.injective ((D.separate _ h).trans (map_zero e.symm).symm)
  complete n h := f.symm.injective ((D.complete _ h).trans (map_zero f.symm).symm)
  normal i m := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact D.normal i _
  lowest i h m := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact D.lowest i h _
  raised i h he m := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact D.raised i h he _

#print axioms Transition.conjugate
end ClassicalFPP.SectionSix.IntegralDatum

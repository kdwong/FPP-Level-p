import SharedGK.Modules.Basic
import AlgebraicFPP.MultiplicityOneRetraction
import AlgebraicFPP.SimpleCoefficient

/-! Detection by simple compact types over a complex coordinate algebra. -/
noncomputable section
open Module Langlands.RealCoveringGroups TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 525000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.RationalComodule
namespace PlaneProjection
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (hB : AlgebraicPointsSeparate B) (hr : IsLinearlyReductive.{0} B)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [c : TauCeti.Comodule ℂ B V] [d : TauCeti.Comodule ℂ B W]

include hB hr
theorem retract (f : Hom ℂ B V W) (hi : Function.Injective f) :
    ∃ g : Hom ℂ B W V, ∀ v, g (f v) = v := by
  obtain ⟨g,hg⟩ := exists_inner_inverse hB hr f
  exact ⟨g, fun v ↦ hi (hg v)⟩

omit hB hr in
def Separates (B : Type) [CommRing B] [HopfAlgebra ℂ B] (v : V)
    [cc : TauCeti.Comodule ℂ B V] : Prop :=
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : FiniteDimensional ℂ U)
    (_ : Nontrivial U) (a : TauCeti.Comodule ℂ B U),
    letI := a
    (∀ S : TauCeti.Subcomodule ℂ B U, S = ⊥ ∨ S = ⊤) ∧ ∃ f : Hom ℂ B V U, f v ≠ 0

theorem finite_separates [FiniteDimensional ℂ V] (v : V) (hv : v ≠ 0) : Separates B v := by
  classical
  generalize he : finrank ℂ V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hs : ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤
    · exact ⟨V,_,_,inferInstance,⟨v,0,hv⟩,c,hs,Hom.id ℂ B V,hv⟩
    push Not at hs
    obtain ⟨S,h₀,h₁⟩ := hs
    by_cases h : v ∈ S
    · have ht : S.toSubmodule < ⊤ :=
        lt_of_le_of_ne le_top (fun e ↦ h₁ (TauCeti.Subcomodule.toSubmodule_eq_top.mp e))
      have hlt : finrank ℂ S < n := by
        change finrank ℂ S.toSubmodule < n
        simpa only [finrank_top,he] using Submodule.finrank_lt_finrank_of_lt ht
      let := S.instComodule
      let u : S := ⟨v,h⟩
      have hu : u ≠ 0 := fun e ↦ hv (congrArg Subtype.val e)
      obtain ⟨U,_,_,hU,nt,a,ha,p,hp⟩ := ih _ hlt u hu rfl
      let := a
      obtain ⟨g,hg⟩ := retract hB hr S.subtype (fun _ _ e ↦ Subtype.ext e)
      refine ⟨U,_,_,hU,nt,a,ha,p.comp g,?_⟩
      change p (g (S.subtype u)) ≠ 0
      rwa [hg]
    let := quotient S
    have hlt : finrank ℂ (V ⧸ S.carrier) < n := by
      have hh : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr
        (fun e ↦ h₀ (TauCeti.Subcomodule.toSubmodule_eq_bot.mp e))
      have hp : 0 < finrank ℂ S.toSubmodule := finrank_pos
      rw [←he, ← S.toSubmodule.finrank_quotient_add_finrank]
      exact Nat.lt_add_of_pos_right hp
    have hq : quotientMap S v ≠ 0 := fun e ↦ h ((Submodule.Quotient.mk_eq_zero S.carrier).mp e)
    obtain ⟨U,_,_,hU,nt,a,ha,p,hp⟩ := ih _ hlt _ hq rfl
    let := a
    exact ⟨U,_,_,hU,nt,a,ha,p.comp (quotientMap S),hp⟩

theorem separates (v : V) (hv : v ≠ 0) : Separates B v := by
  obtain ⟨S,hf,hs⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := B) v
  let := S.instComodule
  letI : FiniteDimensional ℂ S := hf
  let u : S := ⟨v,hs⟩
  obtain ⟨U,_,_,hU,nt,a,ha,p,hp⟩ := finite_separates hB hr u
    (fun e ↦ hv (congrArg Subtype.val e))
  let := a
  obtain ⟨g,hg⟩ := retract hB hr S.subtype (fun _ _ e ↦ Subtype.ext e)
  refine ⟨U,_,_,hU,nt,a,ha,p.comp g,?_⟩
  change p (g (S.subtype u)) ≠ 0
  rwa [hg]

#print axioms separates
end PlaneProjection
end ClassicalFPP.RationalComodule

import AlgebraicFPP.CharacterLift

/-! A compact character of multiplicity one in a sum of subrepresentations. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} [IsSemisimpleRepresentation ρ]

/-- If a character occurs once in a semisimple representation, its
line in a sum of two invariant subspaces already belongs to one summand. -/
theorem character_mem_sup (S T : Subrepresentation ρ)
    (χ : K → ℂ) (v : V) (hv : ∀ k, ρ k v = χ k • v)
    (hline : ∀ w, (∀ k, ρ k w = χ k • w) → ∃ z : ℂ, w = z • v)
    (h : v ∈ S.toSubmodule ⊔ T.toSubmodule) : v ∈ S ∨ v ∈ T := by
  obtain ⟨U,hU⟩ := exists_isCompl (S ⊓ T)
  have hu : (S.toSubmodule ⊓ T.toSubmodule) ⊔ U.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hU.sup_eq_top
  have hd : (S.toSubmodule ⊓ T.toSubmodule) ⊓ U.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hU.inf_eq_bot
  obtain ⟨s,hs,t,ht,he⟩ := Submodule.mem_sup.mp h
  have ht' : t ∈ (S.toSubmodule ⊓ T.toSubmodule) ⊔ U.toSubmodule := by rw [hu]; trivial
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp ht'
  have hT : y ∈ T.toSubmodule := by
    rw [← hxy] at ht
    exact (T.toSubmodule.add_mem_iff_right hx.2).mp ht
  have hS : v-y ∈ S.toSubmodule := by
    rw [← he,← hxy,← add_assoc,add_sub_cancel_right]
    exact S.toSubmodule.add_mem hs hx.1
  have hχ (k : K) : ρ k y = χ k • y := by
    have hm (W : Subrepresentation ρ) (hw : y ∈ W.toSubmodule) :
        ρ k y - χ k • y ∈ W.toSubmodule :=
      W.toSubmodule.sub_mem (W.apply_mem_toSubmodule k hw) (W.toSubmodule.smul_mem _ hw)
    have hn : ρ k y - χ k • y ∈ S.toSubmodule := by
      have hh := S.toSubmodule.sub_mem (S.toSubmodule.smul_mem (χ k) hS)
        (S.apply_mem_toSubmodule k hS)
      rwa [map_sub,hv,smul_sub,sub_sub_sub_cancel_left] at hh
    have hh : ρ k y - χ k • y ∈ (S.toSubmodule ⊓ T.toSubmodule) ⊓ U.toSubmodule :=
      ⟨⟨hn,hm T hT⟩,hm U hy⟩
    rwa [hd,Submodule.mem_bot,sub_eq_zero] at hh
  obtain ⟨z,hz⟩ := hline y hχ
  by_cases h₀ : z = 0
  · left
    change v ∈ S.toSubmodule
    simpa only [hz,h₀,zero_smul,sub_zero] using hS
  right
  change v ∈ T.toSubmodule
  have hh := T.toSubmodule.smul_mem z⁻¹ hT
  simpa only [hz,smul_smul,inv_mul_cancel₀ h₀,one_smul] using hh

end ClassicalFPP.ABPTV

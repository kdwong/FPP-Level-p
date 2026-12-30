import SharedGK.Modules.Basic
import ClassicalFPP.RationalSemisimple

/-! Lifting compact eigenvectors from a quotient. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 460000
namespace ClassicalFPP.ABPTV

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    {P : HarishChandraPair K g} {X J : HC.{0} P}

/-- Every eigenvector of a quotient of a semisimple compact
representation has a lift with the same eigencharacter. -/
theorem lift_character [IsSemisimpleRepresentation X.obj.compactAction]
    (q : X ⟶ J) (hq : Function.Surjective (GK.linear q.hom)) (χ : K → ℂ)
    (v : J.obj.V) (hv : ∀ k, J.obj.compactAction k v = χ k • v) :
    ∃ u, GK.linear q.hom u = v ∧ ∀ k, X.obj.compactAction k u = χ k • u := by
  let S : Subrepresentation X.obj.compactAction :=
    { toSubmodule := LinearMap.ker (GK.linear q.hom)
      apply_mem_toSubmodule := by
        intro k x hx
        apply LinearMap.mem_ker.mpr
        rw [GK.group,LinearMap.mem_ker.mp hx,map_zero] }
  obtain ⟨T,hT⟩ := exists_isCompl S
  have hi : S.toSubmodule ⊓ T.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hT.inf_eq_bot
  have ht : S.toSubmodule ⊔ T.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hT.sup_eq_top
  obtain ⟨w,hw⟩ := hq v
  have hm : w ∈ S.toSubmodule ⊔ T.toSubmodule := by rw [ht]; trivial
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hm
  have hx' : GK.linear q.hom x = 0 := LinearMap.mem_ker.mp hx
  rw [map_add,hx',zero_add] at hw
  refine ⟨y,hw,fun k ↦ ?_⟩
  have h : X.obj.compactAction k y - χ k • y ∈ S.toSubmodule ⊓ T.toSubmodule :=
    ⟨LinearMap.mem_ker.mpr (by rw [map_sub,GK.group,map_smul,hw,hv,sub_self]),
      T.toSubmodule.sub_mem (T.apply_mem_toSubmodule k hy) (T.toSubmodule.smul_mem _ hy)⟩
  rw [hi,Submodule.mem_bot] at h
  exact sub_eq_zero.mp h

/-- A character of multiplicity one which occurs in the quotient cannot
be annihilated by the quotient map. -/
theorem character_survives [IsSemisimpleRepresentation X.obj.compactAction]
    (q : X ⟶ J) (hq : Function.Surjective (GK.linear q.hom)) (χ : K → ℂ)
    (v : J.obj.V) (hne : v ≠ 0) (hv : ∀ k, J.obj.compactAction k v = χ k • v)
    (u : X.obj.V) (hu : ∀ x, (∀ k, X.obj.compactAction k x = χ k • x) →
      ∃ a : ℂ, x = a • u) : GK.linear q.hom u ≠ 0 := by
  obtain ⟨w,hw,hw'⟩ := lift_character q hq χ v hv
  obtain ⟨a,rfl⟩ := hu w hw'
  intro h
  exact hne (by rw [← hw,map_smul,h,smul_zero])

end ClassicalFPP.ABPTV

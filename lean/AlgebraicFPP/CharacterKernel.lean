import AlgebraicFPP.CharacterLift

/-! Compact characters surviving a quotient. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open RationalComodule WithConv

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {X J : HC.{0} P}

/-- If a character occurs on a single line and survives a quotient,
every linear functional transforming by that character vanishes on
the kernel of the quotient. -/
theorem character_kernel [IsSemisimpleRepresentation X.obj.compactAction]
    (q : X ⟶ J) (χ : K → ℂ) (u : X.obj.V)
    (hu : GK.linear q.hom u ≠ 0)
    (hline : ∀ x, (∀ k, X.obj.compactAction k x = χ k • x) → ∃ a : ℂ, x = a • u)
    (f : Module.Dual ℂ X.obj.V)
    (hf : ∀ k v, f (X.obj.compactAction k v) = χ k * f v)
    (v : X.obj.V) (hv : GK.linear q.hom v = 0) : f v = 0 := by
  let S : Subrepresentation X.obj.compactAction :=
    { toSubmodule := LinearMap.ker f ⊓ LinearMap.ker (GK.linear q.hom)
      apply_mem_toSubmodule := by
        intro k x hx
        exact ⟨LinearMap.mem_ker.mpr (by rw [hf,LinearMap.mem_ker.mp hx.1,mul_zero]),
          LinearMap.mem_ker.mpr (by rw [GK.group,LinearMap.mem_ker.mp hx.2,map_zero])⟩ }
  obtain ⟨T,hT⟩ := exists_isCompl S
  have hi : S.toSubmodule ⊓ T.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hT.inf_eq_bot
  have ht : S.toSubmodule ⊔ T.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hT.sup_eq_top
  have hm : v ∈ S.toSubmodule ⊔ T.toSubmodule := by rw [ht]; trivial
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hm
  have hx₀ : f x = 0 := LinearMap.mem_ker.mp hx.1
  have hx₁ : GK.linear q.hom x = 0 := LinearMap.mem_ker.mp hx.2
  rw [map_add,hx₁,zero_add] at hv
  have he (k : K) : X.obj.compactAction k y = χ k • y := by
    have h : X.obj.compactAction k y - χ k • y ∈ S.toSubmodule ⊓ T.toSubmodule :=
      ⟨⟨LinearMap.mem_ker.mpr (by rw [map_sub,hf,map_smul,smul_eq_mul,sub_self]),
        LinearMap.mem_ker.mpr (by rw [map_sub,GK.group,map_smul,hv,map_zero,smul_zero,sub_self])⟩,
        T.toSubmodule.sub_mem (T.apply_mem_toSubmodule k hy) (T.toSubmodule.smul_mem _ hy)⟩
    rw [hi,Submodule.mem_bot] at h
    exact sub_eq_zero.mp h
  obtain ⟨a,rfl⟩ := hline y he
  rw [map_smul] at hv
  have ha := (smul_eq_zero.mp hv).resolve_right hu
  rw [ha,zero_smul,add_zero,hx₀]

end ABPTV

end ClassicalFPP

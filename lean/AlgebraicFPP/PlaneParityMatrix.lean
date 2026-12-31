import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrientationDensity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The two signs of the determinant. A vector and its parity transform
can be separated simultaneously even in an infinite-dimensional module. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K g V : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {χ : K →* ℤˣ} {r : K} {π : g →ₗ⁅ℂ⁆ End ℂ V}

theorem Orientation.separated [Nontrivial V] (T : Orientation χ ρ) (R : Reflection χ r) :
    ∃ (z : V) (f : Dual ℂ V), f z = 1 ∧ f (T.op z) = 0 := by
  have hp : (T.part 1).toSubmodule ≠ ⊥ := fun h ↦
    T.nonzero R (ε := 1) (by simp) (Subrepresentation.toSubmodule_injective h)
  have hm : (T.part (-1)).toSubmodule ≠ ⊥ := fun h ↦
    T.nonzero R (ε := -1) (by simp) (Subrepresentation.toSubmodule_injective h)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  obtain ⟨y,hy,hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have ex : T.op x = x := by
    simpa only [one_smul] using End.mem_eigenspace_iff.mp (show x ∈ T.op.eigenspace 1 from hx)
  have ey : T.op y = -y := by
    simpa only [neg_one_smul] using End.mem_eigenspace_iff.mp
      (show y ∈ T.op.eigenspace (-1) from hy)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hne
  obtain ⟨ψ,hψ⟩ := Module.Projective.exists_dual_eq_one ℂ hy'
  let f := (4 : ℂ)⁻¹ • (φ + φ.comp T.op + (ψ - ψ.comp T.op))
  refine ⟨x + y, f, ?_, ?_⟩ <;>
    simp only [f,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,map_add,map_neg,ex,ey,hφ,hψ,smul_eq_mul] <;> ring

namespace ParityTensor
variable {Y W : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
   (s : End ℂ V) (t : End ℂ Y)

def Preserves (u : V →ₗ[ℂ] Y) : Prop := ∀ x, t (u x) = u (s x)

def symmetrize (f : Dual ℂ V) (y : Y) : V →ₗ[ℂ] Y :=
  f.smulRight y + (f.comp s).smulRight (t y)

theorem preserves_symmetrize (hs : s * s = 1) (ht : t * t = 1)
    (f : Dual ℂ V) (y : Y) : Preserves s t (symmetrize s t f y) := by
  intro x
  have h₁ : s (s x) = x := LinearMap.congr_fun hs x
  have h₂ : t (t y) = y := LinearMap.congr_fun ht y
  simp only [symmetrize,LinearMap.add_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,
    map_add,map_smul,h₁,h₂,add_comm]

/-- A rank-one map and its conjugate factor together through any
second space with both signs. -/
theorem rank_one (ht : t * t = 1) (y : Y) (g : Dual ℂ Y) (hg : g y = 1)
    (hg' : g (t y) = 0) (f : Dual ℂ V) (x : V) :
    (symmetrize t s g x).comp (symmetrize s t f y) =
      f.smulRight x + s.comp ((f.smulRight x).comp s) := by
  have h₂ : t (t y) = y := LinearMap.congr_fun ht y
  apply LinearMap.ext
  intro u
  simp only [symmetrize,LinearMap.add_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,
    map_add,map_smul,h₂,hg,hg',zero_smul,one_smul,zero_add,add_zero]

end ParityTensor
#print axioms Orientation.separated
#print axioms ParityTensor.rank_one
end ClassicalFPP.SectionSeven

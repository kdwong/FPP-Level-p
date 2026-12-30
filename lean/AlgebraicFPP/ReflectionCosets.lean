import SharedGK.Modules.Basic

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J : Type} [Group K] [Group J]

/-- The two cosets of the determinant-one subgroup, with a specified
reflection in the second coset. -/
structure ReflectionCosets (i : K →* J) where
  injective : Function.Injective i
  det : J →* ℂ
  signs (a : J) : det a = 1 ∨ det a = -1
  positive (k : K) : det (i k) = 1
  kernel (a : J) : det a = 1 → ∃ k, i k = a
  r : J
  square : r * r = 1
  negative : det r = -1

namespace ReflectionCosets
variable {i : K →* J} (C : ReflectionCosets i)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)

theorem either (a : J) : (∃ k, a = i k) ∨ (∃ k, a = i k * C.r) := by
  rcases C.signs a with ha|ha
  · obtain ⟨k,h⟩ := C.kernel a ha
    exact Or.inl ⟨k,h.symm⟩
  · obtain ⟨k,h⟩ := C.kernel (a * C.r) (by rw [map_mul,ha,C.negative,neg_mul_neg,one_mul])
    exact Or.inr ⟨k, by rw [h,mul_assoc,C.square,mul_one]⟩

theorem conjugate (k : K) : ∃ b : K, C.r * i k = i b * C.r := by
  obtain ⟨b,h⟩ := C.kernel (C.r * i k * C.r)
    (by rw [map_mul,map_mul,C.negative,C.positive,mul_one,neg_mul_neg,one_mul])
  exact ⟨b,by rw [h,mul_assoc (C.r * i k),C.square,mul_one]⟩

/-- Evaluation at a group element of the unique left-equivariant
function taking prescribed values at 1 and at the reflection. -/
def value (a : J) : V × V →ₗ[ℂ] V :=
  if C.det a = 1 then
    (ρ (Function.invFun i a)).comp (LinearMap.fst ℂ V V)
  else
    (ρ (Function.invFun i (a * C.r))).comp (LinearMap.snd ℂ V V)

@[simp] theorem value_pos (k : K) (v : V × V) :
    C.value ρ (i k) v = ρ k v.1 := by
  simp [value,C.positive,Function.leftInverse_invFun C.injective k]

@[simp] theorem value_neg (k : K) (v : V × V) :
    C.value ρ (i k * C.r) v = ρ k v.2 := by
  have h : (-1 : ℂ) ≠ 1 := by norm_num
  simp [value,map_mul,C.positive,C.negative,h,mul_assoc,C.square,
    Function.leftInverse_invFun C.injective k]

@[simp] theorem value_one (v : V × V) : C.value ρ 1 v = v.1 := by
  simpa using C.value_pos ρ 1 v

@[simp] theorem value_reflection (v : V × V) : C.value ρ C.r v = v.2 := by
  simpa using C.value_neg ρ 1 v

theorem value_left (k : K) (a : J) (v : V × V) :
    C.value ρ (i k * a) v = ρ k (C.value ρ a v) := by
  rcases C.either a with ⟨b,rfl⟩|⟨b,rfl⟩
  · rw [← map_mul,C.value_pos,C.value_pos,map_mul,Module.End.mul_apply]
  · rw [← mul_assoc,← map_mul,C.value_neg,C.value_neg,map_mul,Module.End.mul_apply]

/-- Right translation on the two values. -/
def translate (a : J) : Module.End ℂ (V × V) :=
  (C.value ρ a).prod (C.value ρ (C.r * a))

theorem value_translate (a b : J) (v : V × V) :
    C.value ρ a (C.translate ρ b v) = C.value ρ (a*b) v := by
  rcases C.either a with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [C.value_pos,C.value_left]; rfl
  · rw [C.value_neg,mul_assoc,C.value_left]; rfl

def induced : Representation ℂ J (V × V) where
  toFun := C.translate ρ
  map_one' := by
    apply LinearMap.ext
    intro v
    exact Prod.ext (C.value_one ρ v) (by
      change C.value ρ (C.r * 1) v = v.2
      rw [mul_one,C.value_reflection])
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    rw [Module.End.mul_apply]
    exact Prod.ext (C.value_translate ρ a b v).symm (by
      change C.value ρ (C.r * (a*b)) v = C.value ρ (C.r*a) (C.translate ρ b v)
      rw [C.value_translate,mul_assoc])

theorem induced_apply (a : J) (v : V × V) :
    C.induced ρ a v = (C.value ρ a v,C.value ρ (C.r*a) v) := rfl

theorem induced_reflection (v : V × V) : C.induced ρ C.r v = (v.2,v.1) := by
  rw [C.induced_apply,C.square,C.value_one,C.value_reflection]

theorem induced_subgroup (a b : K) (h : C.r * i a = i b * C.r) (v : V × V) :
    C.induced ρ (i a) v = (ρ a v.1,ρ b v.2) := by
  rw [C.induced_apply,h,C.value_pos,C.value_neg]

end ReflectionCosets
end ABPTV
end ClassicalFPP

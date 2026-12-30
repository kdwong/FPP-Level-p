import SharedGK.Modules.Basic
import ClassicalFPP.SectionTenIntegral
import AlgebraicFPP.RegularIdentityOnKernel
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace CompactQuotient

open SectionTen
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]
  (r : A →ₐc[ℂ] B) (hi : Function.Injective r)

private theorem finite_translates (b : B) :
    ∃ s : Set B, s.Finite ∧ ∀ k : Points B, leftTranslate k b ∈ Submodule.span ℂ s := by
  suffices ∀ t : B ⊗[ℂ] B, ∃ s : Set B, s.Finite ∧ ∀ k : Points B,
      LinearMap.tensorComponent k.ofConv.toLinearMap t ∈ Submodule.span ℂ s from
    this (TensorProduct.comm ℂ B B (Coalgebra.comul b))
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅,Set.finite_empty,fun k ↦ by rw [map_zero]; exact Submodule.zero_mem _⟩
  | tmul x y =>
    refine ⟨{x},Set.finite_singleton _,fun k ↦ ?_⟩
    rw [LinearMap.tensorComponent_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
  | add a b ha hb =>
    obtain ⟨s,hs,hu⟩ := ha
    obtain ⟨t,ht,hv⟩ := hb
    refine ⟨s ∪ t,hs.union ht,fun k ↦ ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left (hu k))
      (Submodule.span_mono Set.subset_union_right (hv k))

/-- In characteristic zero, injectivity of the tangent map implies
finiteness of the kernel. Translates of the function isolating the
identity constitute a linearly independent family in a finite span. -/
theorem finite_kernel (ht : Function.Injective (coordinateTangentMap r)) :
    Finite (pointPullback (F := ℂ) r).ker := by
  classical
  let D := (pointPullback (F := ℂ) r).ker
  obtain ⟨b,hb,h⟩ := identity_on_kernel r ht
  let v : D → B := fun k ↦ leftTranslate k.val⁻¹ b
  have he (j k : D) : j.val.ofConv (v k) = if k = j then 1 else 0 := by
    change j.val.ofConv (leftTranslate k.val⁻¹ b) = _
    rw [leftTranslate_eval]
    split
    · next hkj => rw [hkj,inv_mul_cancel,hb]
    · next hkj =>
      exact h _ (D.mul_mem (D.inv_mem k.property) j.property)
        (fun e ↦ hkj (Subtype.ext (inv_mul_eq_one.mp e)))
  have hi : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s a ha j hj
    have h₀ := congrArg j.val.ofConv ha
    simpa only [map_sum,map_smul,he,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',if_pos hj,map_zero] using h₀
  obtain ⟨s,hs,hv⟩ := finite_translates b
  letI := hs.to_subtype
  apply LinearIndependent.finite_of_le_span_finite v hi s
  rintro _ ⟨k,rfl⟩
  exact hv k.val⁻¹

end CompactQuotient
end ABPTV
end ClassicalFPP

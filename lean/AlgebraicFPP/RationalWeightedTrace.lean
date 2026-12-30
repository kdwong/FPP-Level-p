import AlgebraicFPP.RationalWeightMatrix
import ClassicalFPP.SectionSixBorelCharacterTangent

/-! Integration of an integral weighted trace by products of determinants. -/
noncomputable section
open Matrix WithConv HopfAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace RationalComodule
variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B] {ι : Type*}

open private ClassicalFPP.SectionSix.groupLikeTangentHom
  from ClassicalFPP.SectionSixBorelCharacterTangent

variable [Fintype ι] [DecidableEq ι]

/-- A matrix representation supported on the level sets of an integral
weight gives a character with the corresponding weighted trace. -/
theorem exists_trace_character (hB : AlgebraicPointsSeparate B)
    (U : Matrix ι ι B)
    (hu : U.map (Bialgebra.counitAlgHom ℂ B) = 1)
    (hm : ∀ x y : WithConv (B →ₐ[ℂ] ℂ),
      U.map (x*y).ofConv = U.map x.ofConv * U.map y.ofConv)
    (m : ι → ℤ) (hs : ∀ i j, m i ≠ m j → U i j = 0) :
    ∃ c : GroupLike ℂ B, ∀ Z : AlgebraicGroupLieAlgebra ℂ B,
      tangentFunctional B Z (c : B) = ∑ i, (m i : ℂ) * tangentFunctional B Z (U i i) := by
  let c := weightDeterminant U m hu hm hs hB
  let s := Finset.univ.image m
  refine ⟨∏ a ∈ s, c a ^ a, fun Z ↦ ?_⟩
  have hd (a : ℤ) :
      tangentFunctional B Z (c a : B) =
        ∑ i, if m i = a then tangentFunctional B Z (U i i) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_subtype _ (p := fun i ↦ m i = a) (by simp)]
    exact determinant_differential _ (weightMatrix_one U hu m a) Z
  change (ClassicalFPP.SectionSix.groupLikeTangentHom Z (∏ a ∈ s, c a ^ a)).toAdd = _
  rw [map_prod]
  simp only [toAdd_prod,map_zpow,toAdd_zpow]
  change (∑ a ∈ s, a • tangentFunctional B Z (c a : B)) = _
  simp only [hd,zsmul_eq_mul,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (m i) (Finset.mem_image_of_mem m (Finset.mem_univ i))]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]

end RationalComodule

end ClassicalFPP

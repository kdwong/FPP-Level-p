import AlgebraicFPP.AngularRootEnumeration
import AlgebraicFPP.QuaternionicHighest

/-! The compact half-sum in the quaternionic special linear case. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta
open PairedSums
local notation "W" => Module.Dual ℂ D.h

def x (i : Fin n) : W := weight C.q (axis i)

theorem sum_root (i j : Fin n) :
    ∃ a : D.h.root, 0 < (a.val D.positiveElement).re ∧ a.val.toLinear = C.x i + C.x j := by
  rw [← sub_neg_eq_add]
  apply C.compact_unit_root (i := .inl i) (j := .inr j) (by simp)
  change 0 < ((weight C.q (axis i) - -weight C.q (axis j)) D.positiveElement).re
  rw [sub_neg_eq_add,LinearMap.add_apply,C.axis_eval,C.axis_eval,Complex.add_re]
  exact add_pos (C.positive i) (C.positive j)

theorem compact_positive_roots :
    (Finset.univ.filter (fun a : D.h.root ↦ 0 < (a.val D.positiveElement).re)).image
        (fun a : D.h.root ↦ a.val.toLinear) =
      (below n).image (minus C.x) ∪ (onOrBelow n).image (plus C.x) := by
  ext v
  rw [Finset.mem_union]
  constructor
  · intro hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z,hz,h⟩ := C.positive_root a (Finset.mem_filter.mp ha).2
    cases hz with
    | diff i j hij =>
      rw [map_sub] at h
      exact Or.inl (Finset.mem_image.mpr ⟨(i,j),by simp [below,hij],h.symm⟩)
    | sum i j =>
      rw [map_add] at h
      apply Or.inr
      rcases le_total i j with hij|hji
      · exact Finset.mem_image.mpr ⟨(i,j),by simp [onOrBelow,hij],h.symm⟩
      · rw [add_comm] at h
        exact Finset.mem_image.mpr ⟨(j,i),by simp [onOrBelow,hji],h.symm⟩
  · rintro (hv|hv)
    · obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨a,ha,h⟩ := C.difference_root (show i < j by simpa [below] using hij)
      rw [map_sub] at h
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,h⟩
    · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨a,ha,h⟩ := C.sum_root i j
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,h⟩

theorem compact_rho : D.rho = triangle C.x := by
  let F (i : Fin n) : W →+ ℂ := (Module.Dual.eval ℂ D.h (C.axes i)).toAddMonoidHom
  have hf (i j) : F i (C.x j) = if i = j then 1 else 0 :=
    (C.axis_eval j _).trans (C.axes_apply i j)
  have hinj : Function.Injective (fun a : D.h.root ↦ a.val.toLinear) := by
    intro a b he
    apply Subtype.ext
    ext T
    exact LinearMap.congr_fun he T
  let S := Finset.univ.filter (fun a : D.h.root ↦ 0 < (a.val D.positiveElement).re)
  have he : (∑ a ∈ S, a.val.toLinear) = triangle C.x + triangle C.x := calc
    _ = ∑ v ∈ S.image (fun a : D.h.root ↦ a.val.toLinear), v :=
      (Finset.sum_image hinj.injOn).symm
    _ = _ := by
      unfold S
      rw [C.compact_positive_roots]
      exact sum_pair_roots C.x F hf
  change (1 / 2 : ℂ) • (∑ a ∈ S, a.val.toLinear) = _
  rw [he,← two_smul ℂ,smul_smul]
  norm_num

end Matrices
end TypeC
end ClassicalFPP.SectionNine

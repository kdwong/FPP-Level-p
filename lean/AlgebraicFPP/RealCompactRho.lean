import AlgebraicFPP.RealPositiveCartan
import AlgebraicFPP.OrthogonalRootSums

/-! The compact Weyl vector in the orthogonal coordinates. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

open PairedSums
local notation "W" => Module.Dual ℂ D.h

abbrev axes : Module.Basis (Fin n) ℂ D.h := Module.Basis.ofEquivFun C.q

theorem axes_apply (i j : Fin n) : C.q (C.axes i) j = if i = j then 1 else 0 := by
  rw [← Module.Basis.ofEquivFun_repr_apply]
  rw [Module.Basis.repr_self,Finsupp.single_apply]

def x (i : Fin n) : W := weight C.q (axis i)

theorem regular_axis (i : Fin n) : (C.x i C.regularElement).re = planeOrder i := by
  rw [x,C.axis_eval,regularElement,TypeC.diag,LinearEquiv.apply_symm_apply,Complex.ofReal_re]

theorem compact_positive_roots :
    (Finset.univ.filter (fun a : D.h.root ↦ 0 < (a.val D.positiveElement).re)).image
        (fun a : D.h.root ↦ a.val.toLinear) =
      longRoots C.x ∪ (if odd then Finset.univ.image C.x else ∅) := by
  ext v
  rw [Finset.mem_union,longRoots,Finset.mem_union]
  constructor
  · intro hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z,m,hz,h⟩ := C.positive_root 0 a (Finset.mem_filter.mp ha).2
    cases hz with
    | diff i j hij =>
      rw [map_sub] at h
      exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨(i,j),by simp [below,hij],h.symm⟩))
    | sum i j hij =>
      rw [map_add] at h
      exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨(i,j),by simp [below,hij],h.symm⟩))
    | short i ho =>
      right
      rw [if_pos ho]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩
  have add_root (a : D.h.root) (w : W) (he : a.val.toLinear = w)
      (hp : 0 < (w C.regularElement).re) :
      w ∈ (Finset.univ.filter (fun a : D.h.root ↦ 0 < (a.val D.positiveElement).re)).image
        (fun a : D.h.root ↦ a.val.toLinear) := by
    refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,he⟩
    apply (C.compact_chamber a).mp
    rw [← he] at hp
    exact hp
  rintro ((hv|hv)|hv)
  · obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hv
    have hl : i < j := by simpa [below] using hij
    obtain ⟨a,h⟩ := C.difference_root hl.ne
    rw [map_sub] at h
    apply add_root a _ h
    change 0 < ((C.x i - C.x j) C.regularElement).re
    rw [LinearMap.sub_apply,Complex.sub_re,C.regular_axis,C.regular_axis]
    exact sub_pos.mpr (planeOrder_anti hl)
  · obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hv
    have hl : i < j := by simpa [below] using hij
    obtain ⟨a,h⟩ := C.sum_root hl.ne
    rw [map_add] at h
    apply add_root a _ h
    change 0 < ((C.x i + C.x j) C.regularElement).re
    rw [LinearMap.add_apply,Complex.add_re,C.regular_axis,C.regular_axis]
    exact add_pos (planeOrder_pos _) (planeOrder_pos _)
  · split at hv
    next ho =>
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨a,h⟩ := C.short_root ho i
      apply add_root a _ h
      change 0 < (C.x i C.regularElement).re
      rw [C.regular_axis]
      exact planeOrder_pos _
    next => simp at hv

theorem compact_rho :
    D.rho + D.rho = triangle C.x + triangle C.x -
      ((∑ i, C.x i) + ∑ i, C.x i) + odd.toNat • ∑ i, C.x i := by
  let F (i : Fin n) : W →+ ℂ := (Module.Dual.eval ℂ D.h (C.axes i)).toAddMonoidHom
  have hf (i j) : F i (C.x j) = if i = j then 1 else 0 :=
    (C.axis_eval j _).trans (C.axes_apply i j)
  have hinj : Function.Injective (fun a : D.h.root ↦ a.val.toLinear) := by
    intro a b he
    apply Subtype.ext
    ext T
    exact LinearMap.congr_fun he T
  let S := Finset.univ.filter (fun a : D.h.root ↦ 0 < (a.val D.positiveElement).re)
  have he : (∑ a ∈ S, a.val.toLinear) = triangle C.x + triangle C.x -
      ((∑ i, C.x i) + ∑ i, C.x i) + odd.toNat • ∑ i, C.x i := calc
    _ = ∑ v ∈ S.image (fun a : D.h.root ↦ a.val.toLinear), v :=
      (Finset.sum_image hinj.injOn).symm
    _ = _ := by
      unfold S
      rw [C.compact_positive_roots]
      exact sum_BD C.x F hf odd
  rw [← he,← two_smul ℂ]
  change (2 : ℂ) • (1 / 2 : ℂ) • (∑ a ∈ S, a.val.toLinear) = _
  rw [smul_smul]
  norm_num


end Matrices
end TypeBD
end ClassicalFPP.SectionNine

import AlgebraicFPP.TypeACoroot

/-! Summation over positive matrix roots, with a possibly nonstandard ordering
of the coordinate axes. -/
noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [Fintype I] [DecidableEq I] {C : PositiveCartan g}

namespace DiagonalRepresentation
variable (M : DiagonalRepresentation C I)

theorem difference_unique (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
    (he : M.e i - M.e j = M.e k - M.e l) : i = k ∧ j = l := by
  obtain ⟨a,ha⟩ := M.differences i j hij
  have hb := ha.trans he
  have h (s : I) : (if s = i then (1 : ℂ) else 0) - (if s = j then 1 else 0) =
      (if s = k then 1 else 0) - (if s = l then 1 else 0) :=
    (M.coroot a i j hij ha s).symm.trans (M.coroot a k l hkl hb s)
  constructor
  · by_contra hn
    have hi := h i
    rw [if_pos rfl,if_neg hij,if_neg hn] at hi
    split at hi <;> norm_num at hi
  · by_contra hn
    have hj := h j
    rw [if_neg hij.symm,if_pos rfl,if_neg hn] at hj
    split at hj <;> norm_num at hj

/-- Each strictly ordered pair occurs exactly once. The summand need not
separate different roots, so the formula applies also after restriction. -/
theorem sum_roots {V : Type*} [AddCommMonoid V] (f : Module.Dual ℂ C.h → V) :
    (∑ a ∈ Finset.univ.filter (fun a : C.h.root ↦ C.rootBase.IsPos a), f (C.rootSystem.root a)) =
    ∑ i, ∑ j, if (M.e j C.positiveElement).re < (M.e i C.positiveElement).re
      then f (M.e i - M.e j) else 0 := by
  let A := Finset.univ.filter (fun a : C.h.root ↦ C.rootBase.IsPos a)
  let T (i : I) := (M.e i C.positiveElement).re
  let B := Finset.univ.filter (fun p : I × I ↦ T p.2 < T p.1)
  let d (p : I × I) := M.e p.1 - M.e p.2
  have hB {i j : I} : (i,j) ∈ B ↔ T j < T i := by simp [B]
  have hne {i j : I} (h : (i,j) ∈ B) : i ≠ j := by
    rintro rfl
    exact (lt_irrefl _ (hB.mp h))
  have hinj : Set.InjOn d B := by
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
    obtain ⟨rfl,rfl⟩ := M.difference_unique i j k l (hne hij) (hne hkl) he
    rfl
  have hpos (a : C.h.root) (i j : I) (ha : C.rootSystem.root a = M.e i - M.e j) :
      a ∈ A ↔ (i,j) ∈ B := by
    rw [show a ∈ A ↔ C.rootBase.IsPos a by simp [A],C.rootBase_isPos_iff,hB]
    change 0 < (C.rootSystem.root a C.positiveElement).re ↔ _
    rw [ha,LinearMap.sub_apply,Complex.sub_re,sub_pos]
  have he : A.image C.rootSystem.root = B.image d := by
    ext w
    constructor
    · intro hw
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨i,j,_,h⟩ := M.roots a
      exact Finset.mem_image.mpr ⟨(i,j),(hpos a i j h).mp ha,h.symm⟩
    · intro hw
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨a,h⟩ := M.differences i j (hne hij)
      exact Finset.mem_image.mpr ⟨a,(hpos a i j h).mpr hij,h⟩
  calc
    _ = ∑ w ∈ A.image C.rootSystem.root, f w :=
      (Finset.sum_image C.rootSystem.root.injective.injOn).symm
    _ = ∑ p ∈ B, f (d p) := by rw [he,Finset.sum_image hinj]
    _ = _ := by simp only [B,d,T,Finset.sum_filter,Fintype.sum_prod_type]

end DiagonalRepresentation
end ClassicalFPP.SectionNine

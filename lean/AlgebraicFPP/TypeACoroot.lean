import AlgebraicFPP.TypeADiagonal

/-! The coordinate differences and coroots of a diagonal representation. -/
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
  {x y : g} {i j : I}

theorem bracket_coordinate
    (hx : M.φ x = Matrix.single i j 1) (hy : M.φ y = Matrix.single j i 1) (k : I) :
    M.e k ⟨⁅x,y⁆,M.unit_bracket_mem hx hy⟩ =
      (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  change M.φ ⁅x,y⁆ k k = _
  rw [M.unit_bracket hx hy, Matrix.sub_apply]
  simp [Matrix.single_apply,eq_comm]

theorem bracket_two (hij : i ≠ j)
    (hx : M.φ x = Matrix.single i j 1) (hy : M.φ y = Matrix.single j i 1) :
    (M.e i - M.e j) ⟨⁅x,y⁆,M.unit_bracket_mem hx hy⟩ = 2 := by
  rw [LinearMap.sub_apply,M.bracket_coordinate hx hy,M.bracket_coordinate hx hy]
  norm_num [hij,hij.symm]

theorem differences (i j : I) (hij : i ≠ j) :
    ∃ α : C.h.root, C.rootSystem.root α = M.e i - M.e j := by
  obtain ⟨x,hx⟩ := M.units i j hij
  obtain ⟨y,hy⟩ := M.units j i hij.symm
  have hx0 : x ≠ 0 := by
    intro h
    have ht := congrArg (fun A : Matrix I I ℂ ↦ A i j) hx
    simp [h] at ht
  let χ : LieModule.Weight ℂ C.h g := ⟨M.e i - M.e j,fun hz ↦ hx0 (by
    simpa only [hz,LieSubmodule.mem_bot] using weightSpace_le_genWeightSpace g
      ((M.e i - M.e j) : C.h → ℂ) (M.unit_weight hx))⟩
  have hχ : χ.IsNonZero := by
    intro hz
    have h0 : (M.e i - M.e j) ⟨⁅x,y⁆,M.unit_bracket_mem hx hy⟩ = 0 :=
      congrFun hz _
    rw [M.bracket_two hij hx hy] at h0
    norm_num at h0
  exact ⟨⟨χ, by simpa only [LieSubalgebra.root, Finset.mem_filter,
    Finset.mem_univ, true_and] using hχ⟩,rfl⟩

theorem coroot (α : C.h.root) (i j : I) (hij : i ≠ j)
    (hr : C.rootSystem.root α = M.e i - M.e j) (k : I) :
    C.rootSystem.coroot' α (M.e k) =
      (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  obtain ⟨x,hx⟩ := M.units i j hij
  obtain ⟨y,hy⟩ := M.units j i hij.symm
  let H : C.h := ⟨⁅x,y⁆,M.unit_bracket_mem hx hy⟩
  have hp : (α.val : C.h → ℂ) = (M.e i - M.e j : Module.Dual ℂ C.h) :=
    funext fun T ↦ LinearMap.congr_fun hr T
  have hn : -(α.val : C.h → ℂ) = (M.e j - M.e i : Module.Dual ℂ C.h) := by
    rw [hp]
    funext T
    simp [neg_sub]
  have he : x ∈ rootSpace C.h (α.val : C.h → ℂ) := by
    rw [hp]
    exact weightSpace_le_genWeightSpace g _ (M.unit_weight hx)
  have hf : y ∈ rootSpace C.h (-(α.val : C.h → ℂ)) := by
    rw [hn]
    exact weightSpace_le_genWeightSpace g _ (M.unit_weight hy)
  have h2 : α.val H = 2 := by
    change C.rootSystem.root α H = 2
    rw [hr]
    exact M.bracket_two hij hx hy
  have hH : H = IsKilling.coroot α.val :=
    IsKilling.eq_coroot_of_mem_corootSpace_of_two α.val
      ((mem_corootSpace α.val).mpr (Submodule.subset_span ⟨x,he,y,hf,rfl⟩)) h2
  change M.e k (IsKilling.coroot α.val) = _
  rw [← hH]
  exact M.bracket_coordinate hx hy k

end DiagonalRepresentation
end ClassicalFPP.SectionNine

import ClassicalFPP.InfinitesimalCharacter
import ClassicalFPP.SectionSixMatrixWeights

/-! Matrix coordinates on a diagonal Cartan subalgebra of type A. -/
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

/-- A faithful representation containing all off-diagonal matrix units
in which the chosen Cartan is diagonal. -/
structure DiagonalRepresentation (C : PositiveCartan g) (I : Type)
    [Fintype I] [DecidableEq I] where
  φ : g →ₗ⁅ℂ⁆ Matrix I I ℂ
  injective : Function.Injective φ
  units (i j : I) : i ≠ j → ∃ x, φ x = Matrix.single i j 1
  diagonal (T : C.h) : φ T.val = Matrix.diagonal fun i ↦ φ T.val i i

namespace DiagonalRepresentation
variable (M : DiagonalRepresentation C I)

def e (i : I) : Module.Dual ℂ C.h :=
  (Matrix.entryLinearMap ℂ ℂ i i).comp (M.φ.toLinearMap.comp C.h.incl.toLinearMap)

theorem e_apply (i : I) (T : C.h) : M.e i T = M.φ T.val i i := rfl

theorem entry (T : C.h) (x : g) (i j : I) :
    M.φ ⁅T.val,x⁆ i j = (M.e i T - M.e j T) * M.φ x i j := by
  rw [M.φ.map_lie, M.diagonal, Ring.lie_def, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal,M.e_apply,M.e_apply]
  ring

theorem roots (α : C.h.root) :
    ∃ i j : I, i ≠ j ∧ C.rootSystem.root α = M.e i - M.e j := by
  obtain ⟨x,_,i,j,_,he⟩ := SectionSix.exists_matrix_weight_entry M.φ.toLinearMap
    M.injective M.e M.entry α.val
  have ha : α.val.IsNonZero := C.h.isNonZero_coe_root α
  refine ⟨i,j,?_,LinearMap.ext he⟩
  rintro rfl
  apply ha
  funext T
  exact (he T).trans (sub_self _)

theorem unit_weight {x : g} {i j : I} (hx : M.φ x = Matrix.single i j 1) :
    x ∈ weightSpace g ((M.e i - M.e j) : C.h → ℂ) := by
  rw [mem_weightSpace]
  intro T
  apply M.injective
  ext a b
  change M.φ ⁅T.val,x⁆ a b = M.φ ((M.e i - M.e j) T • x) a b
  rw [M.entry,map_smul,Matrix.smul_apply,smul_eq_mul,hx,LinearMap.sub_apply]
  by_cases hai : i = a
  · subst a
    by_cases hbj : j = b
    · subst b; rfl
    simp [Matrix.single_apply,hbj,Ne.symm hbj]
  simp [Matrix.single_apply,hai,Ne.symm hai]

theorem unit_bracket {x y : g} {i j : I}
    (hx : M.φ x = Matrix.single i j 1) (hy : M.φ y = Matrix.single j i 1) :
    M.φ ⁅x,y⁆ = Matrix.single i i 1 - Matrix.single j j 1 := by
  rw [M.φ.map_lie,Ring.lie_def,hx,hy,Matrix.single_mul_single_same,
    Matrix.single_mul_single_same,one_mul]

theorem unit_bracket_mem {x y : g} {i j : I}
    (hx : M.φ x = Matrix.single i j 1) (hy : M.φ y = Matrix.single j i 1) :
    ⁅x,y⁆ ∈ C.h := by
  rw [← C.isCartan.self_normalizing,LieSubalgebra.mem_normalizer_iff']
  intro T hT
  have hz : ⁅T,⁅x,y⁆⁆ = 0 := by
    apply M.injective
    ext a b
    change M.φ ⁅(⟨T,hT⟩ : C.h).val,⁅x,y⁆⁆ a b = _
    rw [M.entry,M.unit_bracket hx hy,map_zero,Matrix.zero_apply]
    by_cases h : a = b
    · subst b; simp
    have hs (r : I) : (Matrix.single r r (1:ℂ)) a b = 0 := by
      rw [Matrix.single_apply, if_neg (fun e ↦ h (e.1.symm.trans e.2))]
    rw [Matrix.sub_apply,hs,hs,sub_zero,mul_zero]
  rw [hz]
  exact C.h.zero_mem

end DiagonalRepresentation
end ClassicalFPP.SectionNine

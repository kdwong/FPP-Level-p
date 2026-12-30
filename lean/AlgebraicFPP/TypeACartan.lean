import AlgebraicFPP.TypeADiagonal
import ClassicalFPP.AdaptedPositiveCartan

/-! The diagonal Cartan and a choice of positive roots adapted to its grading. -/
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

/-- A faithful representation with all off-diagonal matrix units.
The commutator of two opposite units gives their diagonal difference. -/
structure MatrixRealization (g I : Type) [LieRing g] [LieAlgebra ℂ g]
    [Fintype I] [DecidableEq I] where
  φ : g →ₗ⁅ℂ⁆ Matrix I I ℂ
  injective : Function.Injective φ
  units (i j : I) : i ≠ j → ∃ x, φ x = Matrix.single i j 1

namespace MatrixRealization
variable (M : MatrixRealization g I)

def diagonal : Submodule ℂ g where
  carrier := {x | ∀ i j, i ≠ j → M.φ x i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i j hij
    rw [map_add,Matrix.add_apply,hx i j hij,hy i j hij,add_zero]
  smul_mem' := by
    intro a x hx i j hij
    rw [map_smul,Matrix.smul_apply,hx i j hij,smul_zero]

theorem diagonal_eq {T : g} (h : T ∈ M.diagonal) :
    M.φ T = Matrix.diagonal fun k ↦ M.φ T k k := by
  ext i j
  rw [Matrix.diagonal_apply]
  split
  · subst j; rfl
  · exact h i j ‹i ≠ j›

theorem bracket_entry {T : g} (h : T ∈ M.diagonal) (x : g) (i j : I) :
    M.φ ⁅T,x⁆ i j = (M.φ T i i - M.φ T j j) * M.φ x i j := by
  rw [M.φ.map_lie,Ring.lie_def,Matrix.sub_apply]
  conv_lhs => rw [M.diagonal_eq h,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem commute {T S : g} (h : T ∈ M.diagonal) (h' : S ∈ M.diagonal) : ⁅T,S⁆ = 0 := by
  apply M.injective
  ext i j
  rw [M.bracket_entry h,map_zero,Matrix.zero_apply]
  rcases eq_or_ne i j with h₁|h₁
  · rw [h₁,sub_self,zero_mul]
  · rw [h' i j h₁,mul_zero]

def h : LieSubalgebra ℂ g where
  toSubmodule := M.diagonal
  lie_mem' := by
    intro T S hT hS
    rw [M.commute hT hS]
    exact M.diagonal.zero_mem

theorem separates (i j : I) (hij : i ≠ j) :
    ∃ T ∈ M.diagonal, M.φ T i i - M.φ T j j = 2 := by
  obtain ⟨x,hx⟩ := M.units i j hij
  obtain ⟨y,hy⟩ := M.units j i hij.symm
  have hb : M.φ ⁅x,y⁆ = Matrix.single i i 1 - Matrix.single j j 1 := by
    rw [M.φ.map_lie,Ring.lie_def,hx,hy,Matrix.single_mul_single_same,
      Matrix.single_mul_single_same,one_mul]
  refine ⟨⁅x,y⁆,?_,?_⟩
  · intro a b hab
    have hs (r : I) : (Matrix.single r r (1:ℂ)) a b = 0 := by
      rw [Matrix.single_apply, if_neg (fun e ↦ hab (e.1.symm.trans e.2))]
    rw [hb,Matrix.sub_apply,hs,hs,sub_zero]
  · rw [hb]
    norm_num [Matrix.single_apply,hij,hij.symm]

instance cartan : M.h.IsCartanSubalgebra where
  nilpotent := by
    letI : IsLieAbelian M.h := ⟨fun T S ↦ Subtype.ext (M.commute T.property S.property)⟩
    infer_instance
  self_normalizing := by
    apply le_antisymm _ M.h.le_normalizer
    intro x hx i j hij
    obtain ⟨T,hT,he⟩ := M.separates i j hij
    have hv : ⁅T,x⁆ ∈ M.diagonal := (M.h.mem_normalizer_iff' x).mp hx T hT
    have hz := hv i j hij
    rw [M.bracket_entry hT,he] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

def positive (T : M.h) : PositiveCartan g := positiveCartanAdaptedTo M.h T

def coordinates (T : M.h) : DiagonalRepresentation (M.positive T) I :=
  ⟨M.φ,M.injective,M.units,fun S ↦ M.diagonal_eq S.property⟩

theorem contains {X : g} {w : I → ℂ} (hX : M.φ X = Matrix.diagonal w) :
    X ∈ M.h := by
  intro i j hij
  rw [hX,Matrix.diagonal_apply_ne _ hij]

end MatrixRealization
end ClassicalFPP.SectionNine

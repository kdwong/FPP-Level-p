import ClassicalFPP.SectionSevenWords
import ClassicalFPP.SpinRepresentations

/-! The lift of an even set of coordinate sign changes in the actual
real spin group. The two rows use the same order. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I] {X : Type*}
    [AddCommGroup X] [Module ℂ X]

variable {c : ℕ}
private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

def minusWord (s : Signs c) (l : List (Fin c)) : List (Fin c) :=
  l.filter fun j ↦ decide (s.val j ≠ 1)

private theorem minusWord_prod (s : Signs c) (l : List (Fin c)) :
    (-1 : ℤˣ) ^ (minusWord s l).length = (l.map s.val).prod := by
  induction l with
  | nil => simp [minusWord]
  | cons i l ih =>
    by_cases hi : s.val i = 1
    · have hl : minusWord s (i :: l) = minusWord s l := by simp [minusWord,hi]
      rw [hl, ih, List.map_cons, List.prod_cons, hi, one_mul]
    have hm := (Int.units_eq_one_or _).resolve_left hi
    have hl : minusWord s (i :: l) = i :: minusWord s l := by simp [minusWord,hi]
    rw [hl, List.length_cons, pow_succ', ih, List.map_cons, List.prod_cons, hm]

theorem minusWord_even (s : Signs c) : Even (minusWord s (order c)).length := by
  have h := minusWord_prod s (order c)
  rw [prod_order, show (∏ i, s.val i) = 1 from s.property] at h
  rcases Nat.even_or_odd (minusWord s (order c)).length with he | ho
  · exact he
  rw [ho.neg_one_pow] at h
  exact absurd (congrArg Units.val h) (by norm_num)

def signLift (e : Fin c ↪ I) (s : Signs c) : compactSpin I := by
  let l := (minusWord s (order c)).map fun i ↦ Pi.basisFun ℝ I (e i)
  refine ⟨(l.map (CliffordAlgebra.ι (realForm I))).prod, ?_⟩
  apply vector_product_mem_spinGroup (realForm I) l
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    rw [typeDCliffordCoordinate_sq]
    norm_num
  · simpa only [l, List.length_map] using minusWord_even s
  simp only [l, List.map_map, Function.comp_def, typeDCliffordCoordinate_sq,
    List.map_const', List.prod_replicate, (minusWord_even s).neg_one_pow]

end ClassicalFPP.SectionSeven.Axes

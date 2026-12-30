import AlgebraicFPP.SpinCompactRows
import AlgebraicFPP.SpinDiagonalLifts
import ClassicalFPP.SpinPlaneAction

/-! The action of the chosen sign lifts in the actual compact row. -/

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

open private ClassicalFPP.SpinClifford.complexify_coordinate from ClassicalFPP.SpinPlaneAction
variable {c : ℕ} (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X) (e : Fin c ↪ I)

private theorem sign_word_action (s : Signs c) (l : List (Fin c)) :
    F (complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ))
      (((minusWord s l).map fun i ↦ Pi.basisFun ℝ I (e i)).map
        (CliffordAlgebra.ι (realForm I))).prod) =
      (l.map ((ofClifford F e).step s)).prod := by
  induction l with
  | nil => simp [minusWord]
  | cons i l ih =>
    by_cases hi : s.val i = 1
    · have hl : minusWord s (i :: l) = minusWord s l := by simp [minusWord,hi]
      rw [hl, ih, List.map_cons, List.prod_cons, step, if_pos hi, one_mul]
    have hl : minusWord s (i :: l) = i :: minusWord s l := by simp [minusWord,hi]
    rw [hl, List.map_cons, List.map_cons, List.prod_cons, map_mul, map_mul, ih,
      ClassicalFPP.SpinClifford.complexify_coordinate, List.map_cons, List.prod_cons, step, if_neg hi]
    rfl

theorem full_sign_action (s : Signs c) :
    fullRepresentation F (signLift e s) = (ofClifford F e).lift s :=
  sign_word_action F e s (order c)

theorem compact_sign_action (ε : ℂ) (s : Signs c) :
    compactRow F ε (signLift e s) = (preserves_spinRow F e ε).onRow s := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [compactRow_val, full_sign_action]
  rfl

end ClassicalFPP.SectionSeven.Axes

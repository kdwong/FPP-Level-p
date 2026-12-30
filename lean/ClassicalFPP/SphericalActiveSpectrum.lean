import ClassicalFPP.SphericalActiveGrading
import ClassicalFPP.MatrixResolutionSpectrum
import AlgebraicFPP.SphericalMatrixAdjoint
import ClassicalFPP.OrdinaryElementCentralizer

/-! The ordinary minimal parabolic and its Levi in split and quaternionic coordinates. -/
noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

/-- A split element whose adjoint grading is strictly decreasing on the blocks. -/
def standardSplit : l := L.symm (gradingMatrix n T)

theorem split_grading : (resolution n T).Grading (L.toLieHom (standardSplit L)) height := by
  change (resolution n T).Grading (L (L.symm _)) height
  rw [L.apply_symm_apply]
  exact grading

theorem split_span :
    (⨆ z : ℂ, (ad ℂ l (standardSplit L)).eigenspace z) = ⊤ :=
  (split_grading L).span L.injective

theorem split_real (z : ℂ) (X : l) (hx : X ≠ 0) (he : ⁅standardSplit L,X⁆ = z • X) :
    z.im = 0 := (split_grading L).real L.injective z X hx he

theorem split_parabolic : nonnegativeAdjointSubalgebra (standardSplit L) = upperBlocks L := by
  ext X
  exact ((split_grading L).mem_iff L.injective X).trans (upper_iff (L X))

theorem split_centralizer (X : l) :
    X ∈ OrdinaryInduction.SRV.elementCentralizer (standardSplit L) ↔
      ∀ a b : J, a.1 ≠ b.1 → L X a b = 0 := by
  have hd : Function.Injective (height (n := n)) := by
    intro i j e
    exact Fin.ext (Nat.cast_injective (R := ℝ) (neg_injective e))
  change ⁅standardSplit L,X⁆ = 0 ↔ _
  rw [(split_grading L).centralizes_iff L.injective hd]
  constructor
  · intro h a b hab
    have he := h a.1 b.1 hab
    simpa [ActiveBlock.block_apply] using congrArg (fun M ↦ M a b) he
  · intro h i j hij
    ext a b
    rw [ActiveBlock.block_apply,Matrix.zero_apply]
    split
    · rename_i h'
      exact h a b (by rw [h'.1,h'.2]; exact hij)
    · rfl

theorem split_centralizer_axes (X : l) :
    X ∈ OrdinaryInduction.SRV.elementCentralizer (standardSplit L) ↔
      ∀ j : I, ⁅L.symm (axis T j),X⁆ = 0 := by
  rw [split_centralizer]
  constructor
  · intro h j
    apply L.injective
    change L ⁅L.symm (axis T j),X⁆ = L 0
    rw [L.map_lie,L.apply_symm_apply,map_zero]
    ext a b
    rw [axis_bracket,Matrix.zero_apply]
    by_cases hab : a.1 = b.1
    · rw [hab,sub_self,zero_mul]
    rw [h a b hab,mul_zero]
  · intro h a b hab
    have he := congrArg L (h a.1)
    rw [L.map_lie,L.apply_symm_apply,map_zero] at he
    have he' := congrArg (fun M ↦ M a b) he
    simpa [axis_bracket,Ne.symm hab] using he'

end ClassicalFPP.SectionNine.CompactInduction

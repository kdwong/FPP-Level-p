import ClassicalFPP.PairedDiagonal

/-! Extension by zero of a square matrix on a set of indices. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionEight

variable {ι κ : Type} {j : ι → κ}

/-- The matrix on the larger set has the prescribed entries on the
image of the smaller set and vanishes off its square. -/
structure ExtendsBlock (j : ι → κ) (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) : Prop where
  entry : ∀ i k, Y (j i) (j k) = X i k
  support : ∀ i k, Y i k ≠ 0 → i ∈ Set.range j ∧ k ∈ Set.range j

namespace ExtendsBlock
variable {X : Matrix ι ι ℂ} {Y Z : Matrix κ κ ℂ}

theorem unique (h : ExtendsBlock j X Y) (h' : ExtendsBlock j X Z) : Y = Z := by
  ext i k
  by_cases hi : i ∈ Set.range j ∧ k ∈ Set.range j
  · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := hi
    rw [h.entry,h'.entry]
  exact (not_ne_iff.mp (mt (h.support i k) hi)).trans
    (not_ne_iff.mp (mt (h'.support i k) hi)).symm

variable [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
attribute [local instance 100] LieRing.ofAssociativeRing

theorem diagonal_lie {v : ι → ℂ} {w : κ → ℂ} (h : ExtendsBlock j X Y)
    (hv : ∀ i, w (j i) = v i) :
    ExtendsBlock j ⁅diagonal v,X⁆ ⁅diagonal w,Y⁆ := by
  constructor
  · intro a b
    simp only [Ring.lie_def,Matrix.sub_apply,diagonal_mul,
      mul_diagonal,h.entry,hv]
  intro i k hik
  apply h.support
  intro hz
  apply hik
  simp [Ring.lie_def,diagonal_mul,mul_diagonal,hz]

theorem diagonal_of_support {v : ι → ℂ} {w : κ → ℂ}
    (hj : Function.Injective j) (hv : ∀ i, w (j i) = v i)
    (hw : ∀ i, w i ≠ 0 → i ∈ Set.range j) :
    ExtendsBlock j (diagonal v) (diagonal w) := by
  constructor
  · intro i k
    simp only [diagonal_apply,hj.eq_iff,hv]
  intro i k h
  by_cases e : i = k
  · subst k
    rw [diagonal_apply_eq] at h
    exact ⟨hw i h,hw i h⟩
  exact (h (by simp [diagonal_apply,e])).elim

end ExtendsBlock
end ClassicalFPP.SectionEight

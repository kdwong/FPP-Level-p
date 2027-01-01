import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralPairedRotation
import AlgebraicFPP.IntegralFlagNumbering

/-! Evaluation on the positive isotropic plane in the ordered basis of its two axes. -/

noncomputable section
open Matrix Module LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 480000
namespace ClassicalFPP.OrdinaryGrading.PairedAxes
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [DecidableEq J] [Fintype J] (R : IntegralDatum)
  (l r : Fin R.c ↪ J) (hd : ∀ i j, l i ≠ r j)
open SectionSix.IntegralDatum

def index (i : Fin R.r) (j : Fin 2) :=
  R.realNumbering (if j = 0 then R.plusAxis i else R.minusAxis i)

def fullRotation : Matrix J J ℂ :=
  ∑ t, Complex.I • rotation l r (R.realNumbering (R.plusAxis t)) (R.realNumbering (R.minusAxis t))

include hd in
theorem commutes_full (x : Fin R.blockNumber → ℂ) :
    ⁅fullRotation R l r, split l r (x ∘ R.blockAt)⁆ = 0 := by
  rw [fullRotation,sum_lie]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [smul_lie,commutes l r hd _ (by simp only [Function.comp_apply,blockAt_plus,blockAt_minus]),smul_zero]

private theorem pos (i : Fin R.r) : R.plusAxis i = .inl (.inl i) := rfl
private theorem neg (i : Fin R.r) : R.minusAxis i = .inl (.inr i) := rfl

include hd in
theorem split_plane (x : Fin R.blockNumber → ℂ) (i : Fin R.r) (j k : Fin 2) :
    split l r (x ∘ R.blockAt) (r (index R i j)) (l (index R i k)) +
    split l r (x ∘ R.blockAt) (r (index R i j)) (r (index R i k)) =
    if j = k then x (R.slot (.inr i)) else 0 := by
  rw [split_entries l r hd]
  fin_cases j <;> fin_cases k <;>
    simp [index, blockAt_numbering, blockOf,pos,neg]

include hd in
theorem rotation_plane (i : Fin R.r) (j k : Fin 2) :
    fullRotation R l r (r (index R i j)) (l (index R i k)) +
    fullRotation R l r (r (index R i j)) (r (index R i k)) =
    (!![0,-Complex.I;Complex.I,0] : Matrix (Fin 2) (Fin 2) ℂ) j k := by
  simp only [fullRotation,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    ← Finset.sum_add_distrib,←mul_add,rotation_entries l r hd]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · fin_cases j <;> fin_cases k <;> simp [index,pos,neg]
  intro t _ h
  fin_cases j <;> simp [index,pos,neg,h.symm]

#print axioms commutes_full
#print axioms rotation_plane
end ClassicalFPP.OrdinaryGrading.PairedAxes

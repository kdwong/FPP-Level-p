import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagParameter
import ClassicalFPP.SectionSixHarmonicColumns

/-! Each split direction consists of one real axis or the two axes of a plane. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 460000
namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionSeven SectionSeven.SignedOrder

variable (R : IntegralDatum)

def realNumbering : R.Axis ≃ Fin R.c :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (by unfold c; omega))

def blockOf : R.Axis → R.Blocks
  | .inl (.inl i) => .inr i
  | .inl (.inr i) => .inr i
  | .inr i => .inl i

def blockAt (i : Fin R.c) : Fin R.blockNumber :=
  R.slot (R.blockOf (R.realNumbering.symm i))

theorem blockAt_numbering (j : R.Axis) :
    R.blockAt (R.realNumbering j) = R.slot (R.blockOf j) := by
  rw [blockAt,Equiv.symm_apply_apply]

theorem blockAt_real (i : Fin R.f) : R.blockAt (R.realNumbering (R.realAxis i)) =
    R.slot (.inl i) := R.blockAt_numbering _

theorem blockAt_plus (i : Fin R.r) : R.blockAt (R.realNumbering (R.plusAxis i)) =
    R.slot (.inr i) := R.blockAt_numbering _

theorem blockAt_minus (i : Fin R.r) : R.blockAt (R.realNumbering (R.minusAxis i)) =
    R.slot (.inr i) := R.blockAt_numbering _

theorem line_sum {V : Type} [AddCommMonoid V] (g : Fin R.c → V) (i : Fin R.f) :
    (∑ j, if R.blockAt j = R.slot (.inl i) then g j else 0) =
    g (R.realNumbering (R.realAxis i)) := by
  rw [← R.realNumbering.sum_comp (fun j ↦ if R.blockAt j = R.slot (.inl i) then g j else 0)]
  unfold Axis
  simp only [Fintype.sum_sum_type,blockAt_numbering,Equiv.apply_eq_iff_eq,blockOf,
    reduceCtorEq,if_false,Finset.sum_const_zero,Sum.inl.injEq,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,zero_add]
  rfl

theorem plane_sum {V : Type} [AddCommMonoid V] (g : Fin R.c → V) (i : Fin R.r) :
    (∑ j, if R.blockAt j = R.slot (.inr i) then g j else 0) =
    g (R.realNumbering (R.plusAxis i)) + g (R.realNumbering (R.minusAxis i)) := by
  rw [← R.realNumbering.sum_comp (fun j ↦ if R.blockAt j = R.slot (.inr i) then g j else 0)]
  unfold Axis
  simp only [Fintype.sum_sum_type,blockAt_numbering,Equiv.apply_eq_iff_eq,blockOf,
    reduceCtorEq,if_false,Finset.sum_const_zero,Sum.inr.injEq,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,add_zero]
  rfl

#print axioms line_sum
#print axioms plane_sum
end ClassicalFPP.SectionSix.IntegralDatum

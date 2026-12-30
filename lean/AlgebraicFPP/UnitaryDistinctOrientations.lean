import AlgebraicFPP.UnitaryPositiveOrientations

/-! The compact highest weight determines the orientation of every parallelogram. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {n m p q : ℕ}

variable (d : UnitaryBlockDatum p q)

theorem orient_lowest_inj (hd : d.IsValid) (s t : Fin d.length → Bool)
    (h : (d.orient s).lowestWeight = (d.orient t).lowestWeight)
    (k : Fin d.length) (hk : (d.block k).IsParallelogram) : s k = t k := by
  obtain ⟨i,hi⟩ := d.top_from_parallelogram hd k hk
  have he := congrArg (fun w : UnitaryWeight p q ↦ w.top i) h
  change (d.orient s).topRowValue (d.topBlock i) = (d.orient t).topRowValue (d.topBlock i) at he
  rw [hi] at he
  have hv : ((d.orient s).block k).orientationOffset =
      ((d.orient t).block k).orientationOffset := by
    unfold topRowValue at he
    exact add_left_cancel (add_right_cancel he)
  rw [orient_offset,orient_offset] at hv
  have hn : (d.block k).orientationOffset ≠ 0 := by
    unfold UnitaryBlock.orientationOffset
    rcases hk with e|e <;> rw [e] <;> norm_num
  have hne : -(d.block k).orientationOffset ≠ (d.block k).orientationOffset :=
    fun e ↦ hn (by linarith only [e])
  cases hs : s k <;> cases ht : t k <;> simp [hs,ht,hne,Ne.symm hne] at hv ⊢

theorem positive_lowest_injective (hd : d.IsValid) :
    Function.Injective (fun u : d.PositiveParallelogram → Bool ↦
      (d.orient (d.extendPositive u)).lowestWeight) := by
  intro u v he
  funext k
  have h := d.orient_lowest_inj hd _ _ he k.val k.property.1
  rwa [extendPositive_apply,extendPositive_apply] at h

end UnitaryBlockDatum

end ClassicalFPP

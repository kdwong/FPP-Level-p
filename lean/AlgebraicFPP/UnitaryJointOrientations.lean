import AlgebraicFPP.UnitaryWallCharacters
import AlgebraicFPP.UnitaryDistinctOrientations

/-! Separating the singular and strictly positive parallelograms. -/
noncomputable section
open Matrix ClassicalFPP.UnitaryRows
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- The first component distinguishes the simple constituents. The
second distinguishes lowest weights within that constituent. -/
def jointOrientation (t : d.Wall → Bool) (u : d.PositiveParallelogram → Bool)
    (k : Fin d.length) : Bool :=
  if h : (d.block k).IsParallelogram ∧ ∃ i, (d.block k).exponent i = 0
  then t ⟨k,h⟩ else d.extendPositive u k

theorem joint_wall (t : d.Wall → Bool) (u : d.PositiveParallelogram → Bool)
    (k : d.Wall) : d.jointOrientation t u k.val = t k := by
  rw [jointOrientation,dif_pos k.property]

theorem joint_positive (t : d.Wall → Bool) (u : d.PositiveParallelogram → Bool)
    (k : d.PositiveParallelogram) : d.jointOrientation t u k.val = u k := by
  have h : ¬ ((d.block k.val).IsParallelogram ∧ ∃ i, (d.block k.val).exponent i = 0) := by
    rintro ⟨_,i,hi⟩
    exact (k.property.2 i).ne' hi
  rw [jointOrientation,dif_neg h,d.extendPositive_apply]

theorem orient_joint (hd : d.IsValid) (s : Fin d.length → Bool) :
    d.orient (d.jointOrientation (d.atWalls s) (fun k ↦ s k.val)) = d.orient s := by
  apply d.orient_eq_on_parallelograms
  intro k hk
  by_cases hw : ∃ i, (d.block k).exponent i = 0
  · exact d.joint_wall _ _ ⟨k,hk,hw⟩
  have hp (i) : 0 < (d.block k).exponent i :=
    ((hd.1 k).2.2.2 i).lt_of_ne (fun h ↦ hw ⟨i,h.symm⟩)
  exact d.joint_positive _ _ ⟨k,hk,hp⟩

theorem joint_lowest_injective (hd : d.IsValid) :
    Function.Injective (fun z : (d.Wall → Bool) × (d.PositiveParallelogram → Bool) ↦
      (d.orient (d.jointOrientation z.1 z.2)).lowestWeight) := by
  rintro ⟨t,u⟩ ⟨v,w⟩ he
  have h := d.orient_lowest_inj hd (d.jointOrientation t u) (d.jointOrientation v w) he
  apply Prod.ext
  · funext k
    exact (d.joint_wall t u k).symm.trans ((h _ k.property.1).trans (d.joint_wall v w k))
  funext k
  exact (d.joint_positive t u k).symm.trans ((h _ k.property.1).trans (d.joint_positive v w k))

end UnitaryBlockDatum

end ClassicalFPP

import ClassicalFPP.UnitaryBlockInduction

/-! Order of the actual split exponents in the prescribed Borel. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- The split parameter is weakly decreasing on each block,
including its paired negative entries and any unmatched middle entry. -/
theorem split_antitone (hd : d.IsValid) (k : Fin d.length) :
    Antitone (fun i : Fin ((d.block k).topSize + (d.block k).bottomSize) ↦
      d.splitExponent ⟨k,i⟩) := by
  let b := d.block k
  let n := b.topSize + b.bottomSize
  let m := min b.topSize b.bottomSize
  have hm : 2 * m ≤ n := by dsimp [m,n]; omega
  have ho : Antitone b.exponent := (hd.1 k).2.2.1
  have hp : ∀ i, 0 ≤ b.exponent i := (hd.1 k).2.2.2
  intro i j hij
  have h : i.val ≤ j.val := hij
  have hj : j.val < n := j.isLt
  change (if h : j.val < m then b.exponent ⟨j.val,h⟩
    else if h : n - 1 - j.val < m then -b.exponent ⟨n - 1 - j.val,h⟩ else 0) ≤
    (if h : i.val < m then b.exponent ⟨i.val,h⟩
    else if h : n - 1 - i.val < m then -b.exponent ⟨n - 1 - i.val,h⟩ else 0)
  split_ifs <;> first
    | omega
    | exact ho (Fin.le_iff_val_le_val.mpr h)
    | exact neg_le_neg (ho (Fin.le_iff_val_le_val.mpr (Nat.sub_le_sub_left h _)))
    | exact le_trans (neg_nonpos.mpr (hp _)) (hp _)
    | exact neg_nonpos.mpr (hp _)
    | exact hp _
    | exact le_rfl

/-- Each pair of distinct levels has strictly positive difference
in the orientation of the given upper triangular Borel. -/
theorem split_levels_positive (hd : d.IsValid) (k : Fin d.length)
    (i j : Fin ((d.block k).topSize + (d.block k).bottomSize)) (h : i < j)
    (hne : d.splitExponent ⟨k,i⟩ ≠ d.splitExponent ⟨k,j⟩) :
    0 < d.splitExponent ⟨k,i⟩ - d.splitExponent ⟨k,j⟩ :=
  sub_pos.mpr (lt_of_le_of_ne (d.split_antitone hd k h.le) hne.symm)

end UnitaryBlockDatum

end ClassicalFPP

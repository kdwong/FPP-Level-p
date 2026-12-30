import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryIntervalNegative
import AlgebraicFPP.UnitaryCrossExtremal
import AlgebraicFPP.Symplectic.UnitaryPieri

/-! The two directions of the interval witness in the original rows. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryBlockDatum UnitaryRows
local notation "i₁" => (fun i : Fin p ↦ finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q))
local notation "i₂" => (fun i : Fin q ↦ finSumFinEquiv (Sum.inr i : Fin p ⊕ Fin q))
variable {a b : Fin d.length} {r : Bool}
  {H : (F.representation d).InvariantHermitianForm F.conjugation}

/-- The interval conditions give a negative vector in an actual compact
type of the selected representation, at the specified ends. -/
theorem negative_at_ends (std : C.IsStandard)
    (hd : d.IsValid) (hpos : F.PositiveOn d H d.lowestWeight)
    (hab : a ≤ b) (flat : d.Flat a b r) (free : d.Free a b r)
    (hs : Paired (d.block a)) (hgap : d.IntervalParameter a b r) :
    F.AtEnds d H a b r := by
  letI := R.pair.finite
  obtain ⟨i,j,ends,strict⟩ := d.coordinates hd free
  have htype := C.directional_pieri std.1.1 std.2.1 d.lowestWeight
    hd.2.2.2.2.2.2 (direction r) i j strict
  refine ⟨i,j,ends,strict,?_,htype⟩
  obtain ⟨_,hν,_⟩ := htype
  have hX : C.InInducedSeries d (F.representation d) := (std.2.2 _ hd).2.2
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := hX
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  obtain ⟨Z,hZ,hX⟩ := Q.selected_subquotient hQ
  have hp := Nat.zero_lt_of_lt i.isLt
  have hq := Nat.zero_lt_of_lt j.isLt
  have hu : row p q (i₁ i) = false := by
    simp only [UnitarySection.row,Equiv.symm_apply_apply,Sum.elim_inl]
  have hv : row p q (i₂ j) = true := by
    simp only [UnitarySection.row,Equiv.symm_apply_apply,Sum.elim_inr]
  have hi : d.coordinateBlock (i₁ i) = d.topBlock i := by
    simp only [coordinateBlock,Equiv.symm_apply_apply,Sum.elim_inl]
  have hj : d.coordinateBlock (i₂ j) = d.bottomBlock j := by
    simp only [coordinateBlock,Equiv.symm_apply_apply,Sum.elim_inr]
  cases r
  · obtain ⟨hw,hw'⟩ := minus_extremal d.lowestWeight i j
    exact Q.interval_negative Z std.1 hd hp hq hν (i₂ j) (i₁ i)
      (by change raisedRow p q false (i₂ j) = true; rw [raisedRow, hv] <;> decide)
      (by change raisedRow p q false (i₁ i) = false; rw [raisedRow, hu] <;> decide) hw hw'
      (hi.trans ends.1) (hj.trans ends.2) hab flat hs.2 hgap hZ hX H hpos
  obtain ⟨hw,hw'⟩ := plus_extremal d.lowestWeight i j
  exact Q.interval_negative Z std.1 hd hp hq hν (i₁ i) (i₂ j)
    (by change raisedRow p q true (i₁ i) = true; rw [raisedRow, hu] <;> decide)
    (by change raisedRow p q true (i₂ j) = false; rw [raisedRow, hv] <;> decide) hw hw'
    (hj.trans ends.2) (hi.trans ends.1) hab flat hs.1 hgap hZ hX H hpos

end UnitaryMatrixCoordinates

end ClassicalFPP

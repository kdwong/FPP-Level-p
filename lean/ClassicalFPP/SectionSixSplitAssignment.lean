import ClassicalFPP.SectionSixSplitDiagonal
import ClassicalFPP.SectionSixRationalHalfDeterminant

/-! The normalized action of each real split direction. -/

noncomputable section
open Matrix Module LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing
open SectionFour
universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "M" => UnitaryMatrixLie p q

variable (k : Fin d.length) (r : Fin (min (d.block k).topSize (d.block k).bottomSize))

/-- The two diagonal entries belonging to the same hyperbolic plane. -/
def upperSlot : d.SplitSlot := ⟨k, ⟨r, by omega⟩⟩

def lowerSlot : d.SplitSlot :=
  ⟨k, ⟨(d.block k).topSize + (d.block k).bottomSize - 1 - r.val, by omega⟩⟩

theorem upperSlot_exponent :
    d.splitExponent (upperSlot k r) = (d.block k).exponent r := by
  simp only [UnitaryBlockDatum.splitExponent, upperSlot, dif_pos r.isLt]

theorem lowerSlot_exponent :
    d.splitExponent (lowerSlot k r) = -(d.block k).exponent r := by
  let m := (d.block k).topSize + (d.block k).bottomSize
  have h : ¬ m - 1 - r.val < min (d.block k).topSize (d.block k).bottomSize := by
    dsimp [m]
    omega
  have e : m - 1 - (m - 1 - r.val) = r.val := by dsimp [m]; omega
  have h' : m - 1 - (m - 1 - r.val) < min (d.block k).topSize (d.block k).bottomSize :=
    e.symm ▸ r.isLt
  unfold UnitaryBlockDatum.splitExponent lowerSlot
  dsimp only
  rw [dif_neg h, dif_pos h']
  exact congrArg (fun i ↦ -(d.block k).exponent i) (Fin.ext e)

theorem lowerSlot_rho : d.splitRho (lowerSlot k r) = -d.splitRho (upperSlot k r) := by
  have h : r.val ≤ (d.block k).topSize + (d.block k).bottomSize - 1 := by omega
  have h' : 1 ≤ (d.block k).topSize + (d.block k).bottomSize := by omega
  simp only [UnitaryBlockDatum.splitRho, lowerSlot, upperSlot, Nat.cast_sub h,
    Nat.cast_sub h', Nat.cast_one]
  ring

/-- The infinitesimal generator of the positive split torus on one
assigned pair of isotropic vectors. -/
def splitElement : Q.borel := slotElement Q (upperSlot k r) - slotElement Q (lowerSlot k r)

theorem splitElement_trace : (C.lie (splitElement Q k r : g)).trace = 0 := by
  change (C.lie ((slotElement Q (upperSlot k r) : g) -
    (slotElement Q (lowerSlot k r) : g))).trace = _
  rw [map_sub, Matrix.trace_sub, slotElement_trace, slotElement_trace, sub_self]

/-- Both the block centre and every determinant translation disappear
on a split generator. The assigned exponent and the modular character
remain, with the factor two coming from the two diagonal entries. -/
theorem splitElement_differential :
    unitaryNormalizedBorelDifferential Q (splitElement Q k r) =
      (2 : ℂ) * (((d.block k).exponent r + d.splitRho (upperSlot k r) : ℝ) : ℂ) := by
  rw [splitElement, map_sub, slotElement_differential, slotElement_differential,
    upperSlot_exponent, lowerSlot_exponent, lowerSlot_rho]
  change ((d.leviContent k + _ + _ : ℝ) : ℂ) - ((d.leviContent k + _ + _ : ℝ) : ℂ) = _
  push_cast
  ring

theorem splitElement_action {W : Representations.{u} Q.borelPair} (hW : Q.HasInducingCharacter W)
    (w : W.V) : W.action (splitElement Q k r) w =
      ((2 : ℂ) * (((d.block k).exponent r + d.splitRho (upperSlot k r) : ℝ) : ℂ)) • w := by
  rw [← splitElement_differential Q k r]
  exact hW.2.1 _ w

theorem genuine_splitElement_action {T : Type u} [CommRing T] [HopfAlgebra ℂ T]
    {R : GKCoordinates T Q.borel} [R.Presentation] {π : GKCoordinates.CompactRestriction Q.borelPair R}
    {z : GroupLike ℂ T} {V : Representations.{u} R} (hV : HasGenuineInducingCharacter Q π z V)
    (w : V.V) : V.action (splitElement Q k r) w =
      ((2 : ℂ) * (((d.block k).exponent r + d.splitRho (upperSlot k r) : ℝ) : ℂ)) • w := by
  rw [hV.2.1, splitElement_trace, zero_div, add_zero, splitElement_differential]

end ClassicalFPP.SectionSix

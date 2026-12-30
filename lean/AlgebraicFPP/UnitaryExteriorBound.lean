import AlgebraicFPP.UnitaryExteriorGrade
import AlgebraicFPP.GradeBound

/-! A sharp bound for the relative exterior power at any strictly increasing block grading. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
variable [FiniteDimensional ℂ g]

variable (b : Fin d.length → ℝ) (hb : StrictMono b)

include hb in
theorem exterior_bound (n : ℕ) (H : AlgebraicGroupLieAlgebra ℂ B)
    (hH : C.lie (Q.ambientPair.inclusion H) =
      diagonal (fun i ↦ (b (d.coordinateBlock i) : ℂ))) :
    GradeBound (LieCochain.exteriorAction (Q.stage.compactGrade H) n)
      (d.compactSum (fun i ↦ (b (d.coordinateBlock i) : ℂ))).re := by
  let e := (Fintype.equivFin d.CompactSlot).symm
  let c := Q.compactSlotBasis e
  let S := d.positiveSlots e
  let a (i : I) : ℂ := b (d.coordinateBlock i)
  let w := fun j ↦ a (e j).val.1 - a (e j).val.2
  have hn (j) : (w j).re ≠ 0 := by
    simp only [w,a,Complex.sub_re,Complex.ofReal_re,sub_ne_zero]
    exact fun h ↦ (e j).property.2 (hb.injective h)
  have hS : S = Finset.univ.filter fun j ↦ 0 < (w j).re := by
    ext i
    simp only [S,UnitaryBlockDatum.positiveSlots,Finset.mem_filter,w,a,
      Complex.sub_re,Complex.ofReal_re,sub_pos,hb.lt_iff_lt]
  rw [← d.positiveSlots_trace e a]
  exact (HighestGrade.exterior (Q.stage.compactGrade H) c w
    (Q.compactSlotBasis_eigen e H a hH) S n hn hS).bound

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP

import AlgebraicFPP.UnitaryCompactDegree
import AlgebraicFPP.UnitaryCompactSlotBasis
import AlgebraicFPP.HighestGradeExterior

/-! The extremal exterior weight of the compact tangent quotient. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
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

/-- The highest grade of the exterior coefficient is the trace of
the compact nilradical. Away from the prescribed degree the vector
is zero and all grades are strictly smaller. -/
theorem exterior_grade (n : ℕ) (H : AlgebraicGroupLieAlgebra ℂ B)
    (hH : C.lie (Q.ambientPair.inclusion H) = heightMatrix d) :
    ∃ u : ⋀[ℂ]^n Q.stage.compactDirections,
      HighestGrade (LieCochain.exteriorAction (Q.stage.compactGrade H) n)
        (d.compactSum (fun i ↦ (blockHeight d i : ℂ))) u ∧
      (n ≠ d.inductionDegree → u = 0) ∧
      ∀ (T : AlgebraicGroupLieAlgebra ℂ B) (b : (I) → ℂ),
        C.lie (Q.ambientPair.inclusion T) = diagonal b →
          LieCochain.exteriorAction (Q.stage.compactGrade T) n u = d.compactSum b • u := by
  let e := (Fintype.equivFin d.CompactSlot).symm
  let c := Q.compactSlotBasis e
  let S := d.positiveSlots e
  let w (b : (I) → ℂ) := fun j ↦ b (e j).val.1 - b (e j).val.2
  let a (i : I) := (blockHeight d i : ℂ)
  refine ⟨HighestGrade.wedge c S n,?_,?_,?_⟩
  · rw [← d.positiveSlots_trace e a]
    exact HighestGrade.exterior (Q.stage.compactGrade H) c (w a)
      (Q.compactSlotBasis_eigen e H a hH) S n
      (fun j ↦ d.slot_nonzero (e j)) (d.positiveSlots_eq e)
  · intro hn
    rw [HighestGrade.wedge,dif_neg (show S.card ≠ n by
      rw [show S.card = _ from d.positiveSlots_card e]
      exact Ne.symm hn)]
  intro T b ht
  rw [← d.positiveSlots_trace e b]
  exact HighestGrade.wedge_eigen (Q.stage.compactGrade T) c (w b)
    (Q.compactSlotBasis_eigen e T b ht) S n

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP

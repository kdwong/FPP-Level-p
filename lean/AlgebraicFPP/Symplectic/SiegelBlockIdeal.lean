import AlgebraicFPP.Symplectic.SiegelFineOrder
import ClassicalFPP.SectionFiveQuaternionicSiegelPair
import ClassicalFPP.SectionFiveQuaternionicSiegelCompactComparison

/-! The defining ideal of the algebraic compact block subgroup. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 960000
set_option maxRecDepth 3900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.SiegelBlocks
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ}
private local instance fineCompactOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "S" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "M" => compactFactorUniversalBlocks p q 1
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "ev" => quaternionicSiegelCompactProductEval p q

variable {α : Weight p} {β : Weight q} {d : UnitaryBlockDatum p q} {t : ℤ}
  (hd : d.IsValid) (hw : d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β) t)

local notation "L" => quaternionicContentCoordinates α β
local notation "b" => Sum.elim d.topBlock d.bottomBlock

variable {F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q}
  {C : UnitaryMatrixCoordinates F} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (U : C.BlockInductionCoordinates d B D)


theorem coordinate_matrix (hC : C.compact = compactUnitaryFactorCoordinates p q) :
    C.compactCoordinateMatrix = (compactUnitaryFactorUniversal p q).val := by
  unfold UnitaryMatrixCoordinates.compactCoordinateMatrix
  rw [hC,compactUnitaryFactorUniversal_coordinate_entries]
  rfl

include hd hw in
theorem compact_ideal (hC : C.compact = compactUnitaryFactorCoordinates p q) :
    RingHom.ker U.restriction.toAlgHom.toRingHom =
      Ideal.span {x : S | ∃ i j : Idx, ((L) i : ℂ) ≠ ((L) j : ℂ) ∧ x = (M).val i j} := by
  rw [U.restriction_kernel,UnitaryMatrixCoordinates.blockCompactIdeal,coordinate_matrix hC]
  apply congrArg Ideal.span
  let e : (Idx) ≃ Fin (p + q) := finSumFinEquiv
  have he (i : Idx) : d.coordinateBlock (e i) = (b) i := by
    change Sum.elim d.topBlock d.bottomBlock (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply]
  have hw' (i j : Idx) : ((L) i : ℂ) ≠ ((L) j : ℂ) ↔
      d.coordinateBlock (e i) ≠ d.coordinateBlock (e j) := by
    simp only [he,ne_eq,Complex.ofReal_inj,fine_eq hd hw]
  ext x
  constructor
  · rintro ⟨i,j,hij,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact ⟨i,j,(hw' i j).mpr hij,rfl⟩
  rintro ⟨i,j,hij,rfl⟩
  exact ⟨e i,e j,(hw' i j).mp hij,rfl⟩

end ClassicalFPP.SectionFive.SiegelBlocks

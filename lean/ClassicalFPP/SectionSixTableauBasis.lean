import ClassicalFPP.SectionSixAxisOrder
import ClassicalFPP.SectionSixEquivariantExterior
import ClassicalFPP.SectionSixSaturatedTensor
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! All exterior columns of the small compact representation. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open Representation
namespace IntegralDatum
attribute [local instance] axisOrder
variable (R : IntegralDatum) {K : Type} [Group K]

abbrev Further := {j : R.Col // j ≠ 0}

abbrev FurtherIndex := ∀ j : R.Further, Set.powersetCard R.Axis (R.columnHeight j.val)

abbrev ColumnIndex (n : ℕ) := Set.powersetCard R.Axis (R.r + n) × R.FurtherIndex

abbrev FurtherSpace := PiTensorProduct ℂ (fun j : R.Further ↦
  ↥(⋀[ℂ]^(R.columnHeight j.val) R.SmallSpace))

abbrev ColumnSpace (n : ℕ) := (⋀[ℂ]^(R.r + n) R.SmallSpace) ⊗[ℂ] R.FurtherSpace

/-- The exterior action on the columns strictly to the right of the first. -/
def furtherAction (ρ : Representation ℂ K R.SmallSpace) :
    Representation ℂ K R.FurtherSpace where
  toFun k := PiTensorProduct.map (fun j : R.Further ↦ columnAction ρ (R.columnHeight j.val) k)
  map_one' := by
    simp only [map_one]
    exact PiTensorProduct.map_id
  map_mul' k l := by
    simp only [map_mul]
    exact PiTensorProduct.map_comp _ _

def columnRepresentation (ρ : Representation ℂ K R.SmallSpace) (n : ℕ) :
    Representation ℂ K (R.ColumnSpace n) :=
  (columnAction ρ (R.r + n)).tprod (R.furtherAction ρ)

/-- Tensor basis indexed by the columns of the diagram. -/
def furtherBasisOf (b : Basis R.Axis ℂ R.SmallSpace) : Basis R.FurtherIndex ℂ R.FurtherSpace :=
  _root_.Basis.piTensorProduct (fun j : R.Further ↦ b.exteriorPower (R.columnHeight j.val))

def columnBasisOf (b : Basis R.Axis ℂ R.SmallSpace) (n : ℕ) :
    Basis (R.ColumnIndex n) ℂ (R.ColumnSpace n) :=
  (b.exteriorPower (R.r + n)).tensorProduct (R.furtherBasisOf b)

def furtherBasis : Basis R.FurtherIndex ℂ R.FurtherSpace :=
  R.furtherBasisOf (Pi.basisFun ℂ _)

def columnBasis (n : ℕ) : Basis (R.ColumnIndex n) ℂ (R.ColumnSpace n) :=
  R.columnBasisOf (Pi.basisFun ℂ _) n

def separate : R.Tableau ≃ R.ColumnIndex R.odd.card :=
  (Equiv.piSplitAt (0 : R.Col) (fun j ↦ ↥(Set.powersetCard R.Axis (R.columnHeight j)))).trans
    (Equiv.prodCongr (Equiv.subtypeEquivRight (fun S ↦ by
      change S.card = R.columnHeight 0 ↔ S.card = R.r + R.odd.card
      rw [columnHeight_zero])) (Equiv.refl _))

theorem separate_first (T : R.Tableau) : (R.separate T).1.val = (T 0).val := rfl

theorem separate_further (T : R.Tableau) (j : R.Further) :
    (R.separate T).2 j = T j.val := rfl

def tableauBasis : Basis R.Tableau ℂ (R.ColumnSpace R.odd.card) :=
  (R.columnBasis R.odd.card).reindex R.separate.symm

/-- The fixed monomial of all positive plane vectors to the right of
the first column. It is nonzero also for the empty diagram. -/
def planeDiagram : R.FurtherIndex := fun j ↦
  ⟨R.planeAxes j.val, by
    change (R.planeAxes j.val).card = R.columnHeight j.val
    simp [columnHeight, j.property, planeAxes]⟩

def furtherPlanes : R.FurtherSpace := R.furtherBasis R.planeDiagram

theorem furtherPlanes_ne_zero : R.furtherPlanes ≠ 0 := R.furtherBasis.ne_zero _

theorem separate_planes (S : R.Subset) :
    R.separate (R.addPlanes S) = (R.firstIndex S, R.planeDiagram) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [R.separate_first]
    simp [addPlanes, firstIndex]
  funext j
  rw [R.separate_further]
  simp [addPlanes, j.property, planeDiagram]

theorem tableauBasis_planes (S : R.Subset) :
    R.tableauBasis (R.addPlanes S) = R.filledTensor R.furtherPlanes R.odd.card
      (axisExteriorBasis R.odd.card S) := by
  rw [tableauBasis, Basis.reindex_apply, Equiv.symm_symm, separate_planes,
    columnBasis, columnBasisOf, Basis.tensorProduct_apply]
  change axisExteriorBasis _ (R.firstIndex S) ⊗ₜ[ℂ] R.furtherPlanes = _
  rw [firstIndex_basis]
  rfl

end IntegralDatum
end ClassicalFPP.SectionSix

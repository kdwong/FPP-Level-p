import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryColumnDifferential
import AlgebraicFPP.UnitaryRowSupport

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Matrix TauCeti.GeneralLinear
open ABPTV SectionFour SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p q : ℕ)
local notation "L" => CompactUnitaryFactorAlgebra p q
local notation "B" => ℂ ⊗[ℝ] (L)
local notation "I" => Fin (p+q)
local notation "U" => (compactUnitaryFactorUniversal p q).val
local notation "P₀" => compactUnitaryMatrixPair p q
local notation "V" => (Fin (p+q) → ℂ)
local notation "C₀" => compactUnitaryFactorCoordinates p q

/-- Composing a parametrization with the inclusion of a fibre amounts
to imposing the equation defining the fibre on its image. -/
theorem range_at_zero {E F W : Type*} (r : E → F) (f : F → W)
    (s : W → Prop) (t : W → Prop)
    (h : ∀ y, (∃ e, r e = y) ↔ t (f y))
    (hs : ∀ x, (∃ y, f y = x) ↔ s x) (x : W) :
    (∃ e, f (r e) = x) ↔ s x ∧ t x := by
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨(hs _).mp ⟨_,rfl⟩,(h _).mp ⟨_,rfl⟩⟩
  rintro ⟨hx,ht⟩
  obtain ⟨y,rfl⟩ := (hs _).mpr hx
  obtain ⟨e,rfl⟩ := (h _).mpr ht
  exact ⟨e,rfl⟩

theorem unitary_tangent_range (X : UnitaryMatrixLie p q) :
    (∃ D, (P₀).inclusion D = X) ↔
    X ∈ UnitarySection.compact (UnitarySection.row p q) := by
  rw [UnitarySection.compact_iff]
  constructor
  · rintro ⟨D,rfl⟩
    exact ⟨_,_,(unitary_columns_tangent p q D).trans
      (unitary_columns_at p q (tangentFunctional (B) D) (map_zero _))⟩
  rintro ⟨a,b,rfl⟩
  exact unitary_columns_onto p q a b

end ClassicalFPP.CompactFactor

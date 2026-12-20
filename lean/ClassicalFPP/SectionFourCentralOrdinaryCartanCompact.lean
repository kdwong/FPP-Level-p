import ClassicalFPP.SectionFourCentralOrdinaryCompact
import ClassicalFPP.SectionFourCompactLeviCoordinateAlgebra

/-! The full compact stabilizer of both central Cartan directions. -/

noncomputable section

open Matrix CategoryTheory Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) (μ : Fin n → ℤ)

local notation "H" => coordinateHopfAlgebra ℝ (n + n)
local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "K" => compactLeviCoordinateAlgebra n (signedContent μ)

/-- The closed compact subgroup fixing both the chosen regular real split
element and the original compact-parameter grading. Both equations are
imposed in the original real coordinate algebra. -/
def centralOriginalCommonCompactHopfIdeal : TauCeti.HopfIdeal ℝ H :=
  centralOriginalOrdinaryCompactHopfIdeal s hs ⊔
    compactLeviHopfIdeal n (signedContent μ)

/-- The coordinate algebra of the full common compact stabilizer,
including its disconnected components. -/
abbrev centralOriginalCommonCompactCoordinateAlgebra : CommHopfAlgCat ℝ :=
  CommHopfAlgCat.quotient H
    (centralOriginalCommonCompactHopfIdeal s hs μ)

local notation "T" => centralOriginalCommonCompactCoordinateAlgebra s hs μ

/-- Restriction from the compact stabilizer of the real split element. -/
def centralOriginalCommonOrdinaryRestriction : O ⟶ T :=
  CommHopfAlgCat.quotientMapOfLe H
    (le_sup_left : centralOriginalOrdinaryCompactHopfIdeal s hs ≤
      centralOriginalCommonCompactHopfIdeal s hs μ)

/-- Restriction from the compact Levi of the original parameter. -/
def centralOriginalCommonLeviRestriction : K ⟶ T :=
  CommHopfAlgCat.quotientMapOfLe H
    (le_sup_right : compactLeviHopfIdeal n (signedContent μ) ≤
      centralOriginalCommonCompactHopfIdeal s hs μ)

/-- Both compact restrictions are surjective on coordinate algebras. -/
theorem centralOriginalCommonOrdinaryRestriction_surjective :
    Function.Surjective (centralOriginalCommonOrdinaryRestriction s hs μ).hom := by
  intro x
  obtain ⟨y, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H
    (centralOriginalCommonCompactHopfIdeal s hs μ) x
  exact ⟨(centralOriginalOrdinaryCompactQuotient s hs).hom y,
    CommHopfAlgCat.quotientMapOfLe_mk H
      (le_sup_left : centralOriginalOrdinaryCompactHopfIdeal s hs ≤
        centralOriginalCommonCompactHopfIdeal s hs μ) y⟩

theorem centralOriginalCommonLeviRestriction_surjective :
    Function.Surjective (centralOriginalCommonLeviRestriction s hs μ).hom := by
  intro x
  obtain ⟨y, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H
    (centralOriginalCommonCompactHopfIdeal s hs μ) x
  exact ⟨(compactLeviQuotient n (signedContent μ)).hom y,
    CommHopfAlgCat.quotientMapOfLe_mk H
      (le_sup_right : compactLeviHopfIdeal n (signedContent μ) ≤
        centralOriginalCommonCompactHopfIdeal s hs μ) y⟩

end ClassicalFPP.SectionFour

import ClassicalFPP.SectionFourUnitaryDatumTranslation

/-! Full unitary inducing coefficients for the two recenterings in Lemma 5.1. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open ClassicalFPP.SectionFour

namespace ClassicalFPP.SectionFive

variable {r s : ℕ}

/-- The normalized unitary Levi content is c-(N+1)/2. -/
def quaternionicUnitaryLeviDatum (N : ℕ) (d : UnitaryBlockDatum r s) : UnitaryBlockDatum r s :=
  { d with block := fun k ↦ { d.block k with twiceContent := (d.block k).twiceContent - ((N + 1 : ℕ) : ℤ) } }

/-- The auxiliary folded unitary content is c+(N+1)/2. -/
def quaternionicUnitaryFoldedDatum (N : ℕ) (d : UnitaryBlockDatum r s) : UnitaryBlockDatum r s :=
  { d with block := fun k ↦ { d.block k with twiceContent := (d.block k).twiceContent + ((N + 1 : ℕ) : ℤ) } }

/-- The complete block data differ by the integral determinant translation. -/
theorem quaternionic_unitary_datum_translation (N : ℕ) (d : UnitaryBlockDatum r s) :
    quaternionicUnitaryFoldedDatum N d =
      translateUnitaryDatum (quaternionicUnitaryLeviDatum N d) ((N + 1 : ℕ) : ℤ) := by
  dsimp [quaternionicUnitaryFoldedDatum, quaternionicUnitaryLeviDatum,
    translateUnitaryDatum, translateUnitaryBlock]
  congr 1
  funext k
  congr 1
  omega


end ClassicalFPP.SectionFive

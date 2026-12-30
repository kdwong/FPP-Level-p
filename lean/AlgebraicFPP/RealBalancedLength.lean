import SharedGK.Modules.Basic
import ClassicalFPP.SectionNineParity

/-! Length of the partition in the determinant-invariant case. -/
namespace ClassicalFPP.SectionNine.Rows

/-- Equality of the two residual multiplicities is equivalent to
twice the length of the first column being the ambient dimension. -/
theorem balanced_iff_twice_column {N : ℕ} {μ : Fin N → ℕ} (hm : Admissible N μ) :
    evenCount μ = oddCount μ ↔ 2 * column μ 1 = N := by
  have h := hm.2
  have h₂ := two_le_one μ
  unfold evenCount oddCount
  omega

end ClassicalFPP.SectionNine.Rows

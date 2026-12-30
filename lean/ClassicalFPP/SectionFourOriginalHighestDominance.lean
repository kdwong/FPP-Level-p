import ClassicalFPP.SectionFourOriginalMatrixHighest
import ClassicalFPP.SectionFourMatrixHighestComparison

/-! Dominance of an original rational compact highest weight follows
from its actual finite-dimensional root strings. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

/-- The original highest weight of any rational compact type is dominant;
no separate dominance assumption is required for a reversed lowest type. -/
theorem originalCompactType_highestWeight_antitone
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (μ : Fin (n + 1) → ℤ)
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))) :
    Antitone μ := by
  obtain ⟨v, hv, hdiag, hpos⟩ := originalCompactType_matrixHighestWeight δ μ hδ
  let ρ := originalCompactMatrixAction (n + 1) δ.action
  letI : LieRingModule M (Fin δ.dim → ℂ) := LieRingModule.compLieHom _ ρ
  letI : LieModule ℂ M (Fin δ.dim → ℂ) := LieModule.compLieHom _ ρ
  let ξ := matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ))
  have hξ (H : matrixDiagonalLie (n + 1)) : ⁅(H : M), v⁆ = ξ H • v := by
    have he : Matrix.diagonal H.val.diag = H.val := H.property.diagonal_diag
    have hd := hdiag H.val.diag
    rw [he] at hd
    exact hd
  have hE (i j : Fin (n + 1)) (hij : i < j) :
      ⁅Matrix.single i j (1 : ℂ), v⁆ = 0 := hpos i j hij
  have ha := matrix_highest_realRow_antitone (n + 1) ξ v hv hξ hE
  intro i j hij
  have he := ha hij
  simp only [ξ, matrixRowWeight_diagonalUnit, Complex.intCast_re] at he
  exact_mod_cast he

end ClassicalFPP.SectionFour

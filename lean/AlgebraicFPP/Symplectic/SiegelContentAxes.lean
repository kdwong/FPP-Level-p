import AlgebraicFPP.Symplectic.QuaternionicNestedSiegel
import ClassicalFPP.SectionFiveQuaternionicSiegelPairComparison
import AlgebraicFPP.QuaternionicBasisMatrices

/-! The full Cartan basis in the two nested quaternionic Levis. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxHeartbeats 1550000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t
open CategoryTheory

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal


variable {p q : ℕ} (α : Weight p) (β : Weight q)
    (ha : Antitone α) (hb : Antitone β) (i : Fin p ⊕ Fin q)

local notation "Q" => quaternionicSiegelProperParabolic p q α β ha hb i
local notation "R" => quaternionicContentProperParabolic α β ha hb i
local notation "N" => siegelNestedData α β ha hb i

local notation "b₀" => originalQuaternionicCompactCartanBasis p q
local notation "b₁" => (originalQuaternionicCompactCartanBasis p q).map
  (originalQuaternionicCartanEquiv p q).toLinearEquiv
local notation "J" => quaternionicSiegelLeviLieEquiv p q α β ha hb i
local notation "S" => quaternionicSiegelMatrixCoordinates p q


open Matrix

theorem siegel_content_axis (k : Fin p ⊕ Fin q) :
    (S) ((J).symm (LieSubalgebra.inclusion (N).levi_le
      (LieSubalgebra.inclusion (R).cartan_le_levi ((b₁) k)))) =
      single (finSumFinEquiv k) (finSumFinEquiv k) 1 := by
  rw [quaternionicSiegelLeviLieEquiv_inverse_matrix]
  let E := quaternionicSymplecticComplexification (signaturePlaneSign (Fin p) (Fin q))
    (signaturePlaneSign_square (Fin p) (Fin q))
  change ((E ((b₀) k).val.val).val.toBlocks₁₁).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm = _
  have he : E ((b₀) k).val.val = symplecticLevi (Matrix.diagonal (Pi.single k 1)) :=
    CompactWeightData.quaternionic_basis_matrix p q k
  rw [he,Matrix.diagonal_single]
  change (Matrix.single k k (1 : ℂ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = _
  rw [Matrix.submatrix_single_equiv,Equiv.symm_symm]

end ClassicalFPP.SectionFive

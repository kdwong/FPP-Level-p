import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLineAction

/-! Independent two-dimensional matrix factors inside the actual ordinary Levi. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (s m : ℕ)
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "d" => quaternionicResidualRegularParameters s
local notation "L" => quaternionicResidualOrdinaryLevi s m d

private def independentLineMatrix (i : Fin s) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix A A ℂ := fun u v ↦ match u, v with
  | .inr (.inl j), .inr (.inl k) => if j = i ∧ k = i then B 0 0 else 0
  | .inr (.inl j), .inr (.inr k) => if j = i ∧ k = i then B 0 1 else 0
  | .inr (.inr j), .inr (.inl k) => if j = i ∧ k = i then B 1 0 else 0
  | .inr (.inr j), .inr (.inr k) => if j = i ∧ k = i then B 1 1 else 0
  | _, _ => 0

private theorem independentLineMatrix_centralizes (i : Fin s)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ⁅quaternionicOrdinaryCanonicalSplitLieElement s m d,
      symplecticLevi (independentLineMatrix s m i B)⁆ = 0 := by
  classical
  apply Subtype.ext
  have hd := quaternionicOrdinaryCanonicalLieEquiv_split s m d
  change (quaternionicOrdinaryCanonicalSplitLieElement s m d).val = _ at hd
  change (quaternionicOrdinaryCanonicalSplitLieElement s m d).val *
      symplecticLeviMatrix (independentLineMatrix s m i B) -
    symplecticLeviMatrix (independentLineMatrix s m i B) *
      (quaternionicOrdinaryCanonicalSplitLieElement s m d).val = 0
  rw [hd]
  ext u v
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
  rcases u with (j | (j | j)) | (j | (j | j)) <;>
    rcases v with (k | (k | k)) | (k | (k | k)) <;>
    simp only [symplecticLeviMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.neg_apply, Matrix.transpose_apply, Matrix.zero_apply,
      independentLineMatrix, quaternionicOrdinaryCanonicalSplitEigenvalues,
      quaternionicOrdinaryCanonicalSplitWeights, OrdinaryInduction.splitDiagonalWeights,
      Sum.elim_inl, Sum.elim_inr] <;>
    (try split_ifs with hij) <;>
    first
    | (simp [mul_comm]; done)
    | (rcases hij with ⟨rfl, rfl⟩; ring)

/-- An arbitrary matrix in one prescribed two-dimensional positive block,
with every other positive line block zero, lifted to the original Levi. -/
def quaternionicOrdinaryLineLift (i : Fin s) (B : Matrix (Fin 2) (Fin 2) ℂ) : L :=
  (quaternionicResidualOrdinaryLeviCanonicalEquiv s m d).symm
    ⟨symplecticLevi (independentLineMatrix s m i B),
      independentLineMatrix_centralizes s m i B⟩

/-- The lift has precisely its prescribed positive block on every line. -/
theorem quaternionicOrdinaryLineLift_positiveLineMatrix (i j : Fin s)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    quaternionicResidualOrdinaryPositiveLineMatrix s m j
      (quaternionicOrdinaryLineLift s m i B) = if j = i then B else 0 := by
  classical
  simp only [quaternionicResidualOrdinaryPositiveLineMatrix,
    quaternionicOrdinaryLineLift, LieEquiv.apply_symm_apply]
  ext u v
  fin_cases u <;> fin_cases v <;>
    by_cases h : j = i <;>
    simp [symplecticLevi, symplecticLeviMatrix, independentLineMatrix, h]

end ClassicalFPP.SectionFive

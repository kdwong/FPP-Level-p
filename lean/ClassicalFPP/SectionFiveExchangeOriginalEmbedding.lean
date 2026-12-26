import ClassicalFPP.SectionFiveExchangeWitness
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLie
import ClassicalFPP.SectionFiveQuaternionicComplexification

/-! The exchange matrix algebra in the original quaternionic ambient algebra.

The defining matrix homomorphism is the existing symplectic Levi inclusion
in the prescribed canonical split coordinates. The two original lines may
be ordered by either permutation. Draft awaiting its first examination.
-/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

local notation "A" => Fin 0 ⊕ ExchangeIndex
local notation "ε" => signaturePlaneSign (Fin (2 + 0)) (Fin 2)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "Φ" =>
  LieEquiv.trans (quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _))
    (quaternionicOrdinaryCanonicalLieEquiv 2 0)

/-- Identification of the four positive defining coordinates, retaining
the specified permutation of the two original quaternionic lines. -/
def exchangeOriginalPositiveIndices (e : Fin 2 ≃ Fin 2) : ExchangeIndex ≃ A :=
  (Equiv.sumCongr e e).trans (Equiv.emptySum (Fin 0) ExchangeIndex).symm

/-- The corresponding change of coordinates on the full defining matrix algebra. -/
def exchangeOriginalPositiveMatrices (e : Fin 2 ≃ Fin 2) :
    exchangeMatrix (Fin 2) ≃ₐ[ℂ] Matrix A A ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (exchangeOriginalPositiveIndices e)

/-- The original complex exchange inclusion, obtained by transporting
Section 4's symplectic Levi homomorphism through the established split frame. -/
def exchangeOriginalLieHom (e : Fin 2 ≃ Fin 2) : exchangeMatrix (Fin 2) →ₗ⁅ℂ⁆ g :=
  (Φ).symm.toLieHom.comp
    (symplecticLevi.comp (exchangeOriginalPositiveMatrices e).toAlgHom.toLieHom)

theorem exchangeOriginalLieHom_coordinates (e : Fin 2 ≃ Fin 2)
    (Y : exchangeMatrix (Fin 2)) :
    (Φ) (exchangeOriginalLieHom e Y) = symplecticLevi (exchangeOriginalPositiveMatrices e Y) := by
  exact (Φ).apply_symm_apply _

theorem exchangeOriginalLieHom_injective (e : Fin 2 ≃ Fin 2) :
    Function.Injective (exchangeOriginalLieHom e) := by
  intro X Y h
  have hm := congrArg (Φ) h
  rw [exchangeOriginalLieHom_coordinates, exchangeOriginalLieHom_coordinates] at hm
  apply (exchangeOriginalPositiveMatrices e).injective
  exact congrArg (fun Z : LieAlgebra.Symplectic.sp A ℂ ↦ Z.val.toBlocks₁₁) hm

/-- The original real split parameters corresponding to the exchange
diagonal, with signs transported by the same specified permutation. -/
def exchangeOriginalSplitParameters (e : Fin 2 ≃ Fin 2) (i : Fin 2) : ℝ :=
  if e.symm i = 0 then 1 else -1

private theorem exchangeOriginalPositiveMatrices_diagonal (e : Fin 2 ≃ Fin 2)
    (d : Fin 2 → ℝ) :
    exchangeOriginalPositiveMatrices e
      (Matrix.diagonal (Sum.elim (fun i ↦ (d (e i) : ℂ)) (fun i ↦ (d (e i) : ℂ)))) = Matrix.diagonal
      (fun a : A ↦ (quaternionicOrdinaryCanonicalSplitWeights 2 0
        d a : ℂ)) := by
  ext i j
  change Matrix.diagonal (Sum.elim (fun a ↦ (d (e a) : ℂ)) (fun a ↦ (d (e a) : ℂ)))
      ((exchangeOriginalPositiveIndices e).symm i)
      ((exchangeOriginalPositiveIndices e).symm j) = _
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    rcases i with i | (i | i)
    · exact Fin.elim0 i
    · simp [exchangeOriginalPositiveIndices, quaternionicOrdinaryCanonicalSplitWeights]
    · simp [exchangeOriginalPositiveIndices, quaternionicOrdinaryCanonicalSplitWeights]
  · simp only [Matrix.diagonal_apply_ne _ (fun h ↦ hij
        ((exchangeOriginalPositiveIndices e).symm.injective h)), Matrix.diagonal_apply_ne _ hij]

/-- The entire two-line diagonal family is the complexification of the
original real split family, with the same specified permutation of the lines. -/
theorem exchangeOriginalLieHom_split (e : Fin 2 ≃ Fin 2) (d : Fin 2 → ℝ) :
    exchangeOriginalLieHom e
      (Matrix.diagonal (Sum.elim (fun i ↦ (d (e i) : ℂ)) (fun i ↦ (d (e i) : ℂ)))) =
      (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 2 0 d := by
  apply (Φ).injective
  change (Φ) _ = (Φ) _
  rw [exchangeOriginalLieHom_coordinates]
  have hreal : quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _)
      ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 2 0 d) =
      (quaternionicResidualSplitElement 2 0 d).val := by
    change quaternionicSymplecticComplexificationMap ε
      ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 2 0 d) = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
  change symplecticLevi (exchangeOriginalPositiveMatrices e
      (Matrix.diagonal (Sum.elim (fun i ↦ (d (e i) : ℂ)) (fun i ↦ (d (e i) : ℂ))))) =
    quaternionicOrdinaryCanonicalLieEquiv 2 0
      (quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _)
        ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 2 0 d))
  rw [hreal]
  apply Subtype.ext
  rw [quaternionicOrdinaryCanonicalLieEquiv_split]
  change symplecticLeviMatrix (exchangeOriginalPositiveMatrices e
      (Matrix.diagonal (Sum.elim (fun i ↦ (d (e i) : ℂ)) (fun i ↦ (d (e i) : ℂ))))) = _
  rw [exchangeOriginalPositiveMatrices_diagonal]
  simp only [symplecticLeviMatrix, Matrix.diagonal_transpose,
    ← Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    rcases i with a | a <;>
      simp [Matrix.diagonal, quaternionicOrdinaryCanonicalSplitEigenvalues,
        OrdinaryInduction.splitDiagonalWeights]
  · rcases i with i | i <;> rcases j with j | j <;>
      simp_all [Matrix.fromBlocks, Matrix.diagonal, Matrix.of_apply]

/-- The exchange split diagonal has exactly the original signed parameters. -/
theorem exchangeOriginalLieHom_diagonal (e : Fin 2 ≃ Fin 2) :
    exchangeOriginalLieHom e exchangeDiagonal =
      (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 2 0 (exchangeOriginalSplitParameters e) := by
  have hD : Matrix.diagonal
      (Sum.elim (fun i ↦ (exchangeOriginalSplitParameters e (e i) : ℂ))
        (fun i ↦ (exchangeOriginalSplitParameters e (e i) : ℂ))) = exchangeDiagonal := by
    congr 1
    funext i
    rcases i with i | i <;> fin_cases i <;>
      simp [exchangeOriginalSplitParameters, exchangeDiagonal]
  exact hD ▸ exchangeOriginalLieHom_split e (exchangeOriginalSplitParameters e)

/-- The scalar identity matrix gives the actual common split grading
whose centralizer is the two-line coarse Levi. -/
theorem exchangeOriginalLieHom_one (e : Fin 2 ≃ Fin 2) :
    exchangeOriginalLieHom e 1 =
      (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 2 0 (fun _ ↦ 1) := by
  have hc : Sum.elim (fun _ : Fin 2 ↦ (1 : ℂ)) (fun _ : Fin 2 ↦ (1 : ℂ)) =
      (fun _ : ExchangeIndex ↦ (1 : ℂ)) := by
    funext i
    cases i <;> rfl
  simpa only [Complex.ofReal_one, hc, Matrix.diagonal_one] using
    exchangeOriginalLieHom_split e (fun _ ↦ 1)

/-- The actual original split adjoint action agrees with the specified
two-line diagonal adjoint action on every exchange matrix. -/
theorem exchangeOriginalLieHom_bracket_split (e : Fin 2 ≃ Fin 2)
    (d : Fin 2 → ℝ) (Y : exchangeMatrix (Fin 2)) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 2 0 d, exchangeOriginalLieHom e Y⁆ =
      exchangeOriginalLieHom e
        ⁅Matrix.diagonal (Sum.elim (fun i ↦ (d (e i) : ℂ)) (fun i ↦ (d (e i) : ℂ))), Y⁆ := by
  rw [← exchangeOriginalLieHom_split e d, ← (exchangeOriginalLieHom e).map_lie]

/-- Every exchange matrix belongs to the zero-grade algebra of the
original common split element. -/
theorem exchangeOriginalLieHom_common_split_lie_eq_zero (e : Fin 2 ≃ Fin 2)
    (Y : exchangeMatrix (Fin 2)) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 2 0 (fun _ ↦ 1),
      exchangeOriginalLieHom e Y⁆ = 0 := by
  rw [← exchangeOriginalLieHom_one e, ← (exchangeOriginalLieHom e).map_lie]
  simp only [Ring.lie_def, one_mul, mul_one, sub_self, map_zero]

end ClassicalFPP.SectionFive

import ClassicalFPP.SectionFourTrivialExchangeLieBlock
import ClassicalFPP.SectionFourTrivialRelativeWallEvaluation
import ClassicalFPP.SectionFourLemma47MatrixBlockPoints

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n r : ℕ} {I : Type} [Fintype I] [DecidableEq I]

local notation "B" y => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y
local notation "L" y => lemma47SplitLeviPair y
local notation "l" y => lemma47OriginalSplitLeviLie n y
local notation "c" y => lemma47SplitCompactComplexRestriction y
local notation "M" => symplecticComplexification (I := Fin n)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

theorem lemma47SplitCompactTangent_inclusion_injective (y : Fin n → ℝ) :
    Function.Injective (L y).inclusion := by
  intro D E h
  apply coordinateTangentMap_injective_of_surjective (c y)
    (lemma47SplitCompactComplexRestriction_surjective y)
  apply (originalSymplecticCartanPair n).injective_inclusion
  exact congrArg Subtype.val h

/-- Every skew-symmetric element of the coarse Levi is the image
of a tangent vector of its algebraic compact group. -/
theorem exists_wallCompactTangent_of_skew (y : Fin n → ℝ) (Y : l y)
    (hY : -(M Y.val).val.transpose = (M Y.val).val) :
    ∃ D : AlgebraicGroupLieAlgebra ℂ (B y), (L y).inclusion D = Y := by
  obtain ⟨D,hD⟩ := (compactDefiningSymplecticLieHom_mem_range_iff n (M Y.val)).mpr hY
  have h : Y.val ∈ (lemma47SplitAmbientPair y).inclusion.range := by
    rw [lemma47SplitCompactTangent_range]
    refine ⟨⟨D,(M).injective ?_⟩,lemma47OriginalSplitLevi_le_parabolic n y Y.property⟩
    change M ((M).symm (compactDefiningSymplecticLieHom n D)) = M Y.val
    exact ((M).apply_symm_apply _).trans hD
  obtain ⟨T,hT⟩ := h
  exact ⟨T,Subtype.ext hT⟩

set_option maxHeartbeats 550000 in
/-- In the compact matrix coordinates a skew matrix in the exchanged
block is conjugated by the diagonal phases of the signed frame. -/
theorem exists_wallCompactTangent_of_signedExchange
    (e : Fin r ⊕ I ≃ Fin n) (ε : Fin n → Bool) (y : Fin n → ℝ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (hY : -Y.transpose = Y)
    (hy : signedExchangeSymplecticLieBlock e ε Y ∈ l y) :
    ∃ (D : AlgebraicGroupLieAlgebra ℂ (B y)),
      ((L y).inclusion D).val = signedExchangeSymplecticLieBlock e ε Y ∧
      originalNativeCompactLieEquiv n
        ((originalCompactTangentEquiv n).symm (coordinateTangentMap (c y) D)) =
        Matrix.diagonal (fun j : Fin n ↦ if ε j then Complex.I else 1) *
          exchangeBlockMatrix e Y *
            Matrix.diagonal (fun j : Fin n ↦ if ε j then -Complex.I else 1) := by
  let X : l y := ⟨signedExchangeSymplecticLieBlock e ε Y, hy⟩
  let σ := exchangeSignedAxes ε
  let W := exchangeBlockMatrix e Y
  have hW : -(W).transpose = W := by
    have hBlocks : -(Matrix.fromBlocks Y 0 0 (0 : Matrix I I ℂ)).transpose =
        Matrix.fromBlocks Y 0 0 (0 : Matrix I I ℂ) := by
      simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hY]
    ext j k
    exact congrFun (congrFun hBlocks (e.symm j)) (e.symm k)
  have hWEntry (j k : Fin n) : W k j = -W j k :=
    (congrFun (congrFun hW k) j).symm
  have hskew : -(M X.val).val.transpose = (M X.val).val := by
    ext j k
    obtain ⟨j, rfl⟩ := σ.surjective j
    obtain ⟨k, rfl⟩ := σ.surjective k
    change -(M (signedExchangeSymplecticLieBlock e ε Y)).val (σ k) (σ j) =
      (M (signedExchangeSymplecticLieBlock e ε Y)).val (σ j) (σ k)
    rw [signedExchangeSymplecticLieBlock_entry, signedExchangeSymplecticLieBlock_entry,
      mul_comm (exchangeAxisSign ε k) (exchangeAxisSign ε j)]
    rcases j with j | j <;> rcases k with k | k
    · change -(_ * W k j) = _ * W j k
      rw [hWEntry j k, mul_neg, neg_neg]
    · simp [symplecticLeviMatrix]
    · simp [symplecticLeviMatrix]
    · change -(_ * -W j k) = _ * -W k j
      rw [hWEntry j k, mul_neg, neg_neg, neg_neg]
  obtain ⟨D,hD⟩ := exists_wallCompactTangent_of_skew y X hskew
  refine ⟨D,congrArg Subtype.val hD,?_⟩
  let T := (originalCompactTangentEquiv n).symm (coordinateTangentMap (c y) D)
  have hT : T.val = X.val :=
    (originalCompactTangentEquiv_inclusion n T).symm.trans <|
      (congrArg (fun tangent ↦ (originalSymplecticCartanPair n).inclusion tangent)
        ((originalCompactTangentEquiv n).apply_symm_apply (coordinateTangentMap (c y) D))).trans
        (congrArg Subtype.val hD)
  have h := originalNativeCompactLieEquiv_coordinates n T
  have h' := congrArg (fun v ↦ (originalNativeSymplecticMatrixCoordinates n).lie v) hT
  exact congrArg (fun T : LieAlgebra.Symplectic.sp (Fin n) ℂ ↦ T.val.toBlocks₁₁)
    (h.symm.trans (h'.trans (signedExchangeSymplecticLieBlock_native_skew e ε Y hY)))

end ClassicalFPP.SectionFour

import ClassicalFPP.SectionSixCompactDiagonals

/-! The diagonal Cartan subalgebra inside the original compact algebra. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

section Diagonal

variable {J L : Type*} [Fintype J] [DecidableEq J] [LieRing L] [LieAlgebra ℂ L]

theorem matrixDiagonal_bracket_entry_complex (a : J → ℂ) (X : Matrix J J ℂ) (i j : J) :
    ⁅Matrix.diagonal a, X⁆ i j = (a i - a j) * X i j := by
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

def pairedDiagonalSubalgebra (opp : J → J)
    (F : L →ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)) :
    LieSubalgebra ℂ L where
  carrier := {X | (F X).val.IsDiag}
  zero_mem' := by
    change (F (0 : L)).val.IsDiag
    rw [map_zero]
    exact Matrix.isDiag_zero
  add_mem' {X Y} hX hY := by
    change (F (X + Y)).val.IsDiag
    rw [map_add]
    exact hX.add hY
  smul_mem' z X hX := by
    change (F (z • X)).val.IsDiag
    rw [map_smul]
    exact hX.smul z
  lie_mem' {X Y} hX hY := by
    change (F ⁅X, Y⁆).val.IsDiag
    rw [F.map_lie]
    change ((F X).val * (F Y).val - (F Y).val * (F X).val).IsDiag
    rw [← hX.diagonal_diag, ← hY.diagonal_diag, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    exact (Matrix.isDiag_diagonal _).sub (Matrix.isDiag_diagonal _)

theorem pairedDiagonalSubalgebra_isLieAbelian (opp : J → J)
    (F : L →ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hFinj : Function.Injective F) : IsLieAbelian (pairedDiagonalSubalgebra opp F) := by
  refine ⟨?_⟩
  intro X Y
  apply Subtype.ext
  apply hFinj
  apply Subtype.ext
  change (F ⁅X.val, Y.val⁆).val = (F (0 : L)).val
  rw [map_zero, F.map_lie]
  have hX : (F X.val).val.IsDiag := X.property
  have hY : (F Y.val).val.IsDiag := Y.property
  change (F X.val).val * (F Y.val).val - (F Y.val).val * (F X.val).val = 0
  rw [← hX.diagonal_diag, ← hY.diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  simp only [mul_comm, sub_self]

end Diagonal

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))

def signatureStandardCompactCartan : LieSubalgebra ℂ P.k :=
  pairedDiagonalSubalgebra (orthogonalCompactOpposite E I F K) (signatureCompactLieHom E I F K P)

theorem signatureCompactDiagonal_mem_standardCartan
    (hθ : P.theta = signatureRealCartan E I F K) (t : I ⊕ K → ℂ) :
    signatureCompactDiagonalMap P hθ t ∈ signatureStandardCompactCartan E I F K P := by
  change (signatureCompactLieHom E I F K P (signatureCompactDiagonalMap P hθ t)).val.IsDiag
  change (signatureCompactLieHom E I F K P (signatureCompactDiagonal P hθ t)).val.IsDiag
  rw [signatureCompactDiagonal_image]
  exact Matrix.isDiag_diagonal _

theorem signatureStandardCompactCartan_isLieAbelian :
    IsLieAbelian (signatureStandardCompactCartan E I F K P) :=
  pairedDiagonalSubalgebra_isLieAbelian _ _ (signatureCompactLieHom_injective E I F K P)

theorem signatureStandardCompactCartan_self_normalizing [Subsingleton E] [Subsingleton F]
    (hθ : P.theta = signatureRealCartan E I F K) :
    (signatureStandardCompactCartan E I F K P).normalizer = signatureStandardCompactCartan E I F K P := by
  let a := signatureStandardCompactCartan E I F K P
  apply le_antisymm ?_ a.le_normalizer
  intro X hX
  change (signatureCompactLieHom E I F K P X).val.IsDiag
  intro i j hij
  by_cases hc : orthogonalRowColor E I F K i = orthogonalRowColor E I F K j
  · obtain ⟨t, ht⟩ := signatureCartanDiagonalCoordinate_separates i j hij hc
    let H : P.k := signatureCompactDiagonalMap P hθ t
    have hH : H ∈ a := signatureCompactDiagonal_mem_standardCartan E I F K P hθ t
    have hHX : (signatureCompactLieHom E I F K P ⁅H, X⁆).val.IsDiag :=
      (a.mem_normalizer_iff' X).mp hX H hH
    have hz := hHX hij
    rw [LieHom.map_lie] at hz
    change ⁅(signatureCompactLieHom E I F K P H).val,
      (signatureCompactLieHom E I F K P X).val⁆ i j = 0 at hz
    have hdiag : (signatureCompactLieHom E I F K P H).val =
        Matrix.diagonal (signatureCartanDiagonalCoordinate t) :=
      congrArg Subtype.val (signatureCompactDiagonal_image P hθ t)
    rw [hdiag, matrixDiagonal_bracket_entry_complex] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)
  · exact (matrixTheta_eq_self_iff _ _).mp
      (signatureCompactLieHom_theta E I F K P hθ X) i j hc

theorem isCartanSubalgebra_signatureStandardCompactCartan [Subsingleton E] [Subsingleton F]
    (hθ : P.theta = signatureRealCartan E I F K) :
    (signatureStandardCompactCartan E I F K P).IsCartanSubalgebra := by
  letI := signatureStandardCompactCartan_isLieAbelian E I F K P
  exact ⟨inferInstance, signatureStandardCompactCartan_self_normalizing E I F K P hθ⟩

end ClassicalFPP.SectionSix

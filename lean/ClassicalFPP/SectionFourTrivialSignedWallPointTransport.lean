import ClassicalFPP.SectionFourTrivialWallCompactRestriction
import ClassicalFPP.SectionFourTrivialSignedLevi
import ClassicalFPP.MixedCartanCoordinates

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFour

variable {n : ℕ}

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

local notation "B" y => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "r" y => lemma47SplitCompactComplexRestriction y
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).points
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- The compact quarter turns give the original compact point
conjugating a signed split stabilizer to its absolute grading. -/
def wallSignCompactPoint (ε : Fin n → Bool) : WithConv (A →ₐ[ℂ] ℂ) :=
  let q := MixedCartanCoordinates.complexifyGroup (splitFlagSignChange ε)
  let hq := (mem_symplecticComplexCompact_iff q).mpr (by
    have h := (Matrix.mem_orthogonalGroup_iff' _ _).mp (splitFlagSignChange_orthogonal ε)
    have h' := congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
      X.map (algebraMap ℝ ℂ)) h
    change ((splitFlagSignChange ε).val.map (algebraMap ℝ ℂ)).transpose *
      (splitFlagSignChange ε).val.map (algebraMap ℝ ℂ) = 1
    simpa only [Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_one _ (map_zero _) (map_one _)] using h')
  (compactSymplecticDefiningPointsEquiv n).symm ⟨q,hq⟩

theorem wallSignCompactPoint_matrix (ε : Fin n → Bool) :
    (compactSymplecticDefiningPoints n (wallSignCompactPoint ε)).val =
      MixedCartanCoordinates.complexifyGroup (splitFlagSignChange ε) := by
  exact congrArg Subtype.val ((compactSymplecticDefiningPointsEquiv n).apply_symm_apply _)

theorem wallSignCompactPoint_native (ε : Fin n → Bool) :
    (N (wallSignCompactPoint ε)).val =
      Matrix.diagonal (fun i ↦ if ε i then -Complex.I else 1) := by
  rw [lemma47NativeCompactPhase_matrix]
  rw [← compactSymplecticDefiningPoints_matrix, wallSignCompactPoint_matrix]
  change ((splitFlagSignChangeMatrix ε).map (algebraMap ℝ ℂ)).toBlocks₁₁ +
    Complex.I • ((splitFlagSignChangeMatrix ε).map (algebraMap ℝ ℂ)).toBlocks₁₂ = _
  simp only [splitFlagSignChangeMatrix, Matrix.fromBlocks_map, Matrix.map_neg,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂]
  ext i j
  by_cases h : i = j
  · subst j; cases hi : ε i <;> simp [Matrix.diagonal_apply, hi, Matrix.map_apply, Matrix.smul_apply]
  · simp [Matrix.diagonal_apply, h, Matrix.map_apply, Matrix.smul_apply]

theorem wallSignCompactPoint_inv_native (ε : Fin n → Bool) :
    (N ((wallSignCompactPoint ε)⁻¹)).val =
      Matrix.diagonal (fun i ↦ if ε i then Complex.I else 1) := by
  rw [map_inv (N) (wallSignCompactPoint ε)]
  have h := (N (wallSignCompactPoint ε)).inv_mul
  rw [wallSignCompactPoint_native] at h
  have h' : (Matrix.diagonal (fun i ↦ if ε i then -Complex.I else 1) : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i ↦ if ε i then Complex.I else 1) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j; cases hi : ε i <;> simp [hi,Complex.I_sq]
    · simp [Matrix.diagonal_apply,h]
  calc
    _ = ((N (wallSignCompactPoint ε))⁻¹).val * 1 := (Matrix.mul_one _).symm
    _ = _ := by rw [← h',← Matrix.mul_assoc,h,Matrix.one_mul]

/-- Conjugation transfers the algebraic compact points of a signed
wall to the grading obtained by turning the specified axes. -/
theorem exists_wallTurnedCompactPoint (y : Fin n → ℝ) (ε : Fin n → Bool)
    (p : WithConv ((B y) →ₐ[ℂ] ℂ)) :
    let z := fun i ↦ if ε i then -y i else y i
    let a := wallSignCompactPoint ε
    ∃ p' : WithConv ((B z) →ₐ[ℂ] ℂ),
      BialgHom.mapDomain (r z) p' = a * BialgHom.mapDomain (r y) p * a⁻¹ := by
  intro z a
  let X := (lemma47SplitCompactPointsEquiv y p.ofConv).val
  let a₀ := splitFlagSignChange ε
  let Q := MixedCartanCoordinates.complexifyGroup a₀
  let X₀ : Matrix.symplecticGroup (Fin n) ℂ :=
    ⟨X,(lemma47SplitCompactPointsEquiv y p.ofConv).property.1⟩
  let X₁ := Q * X₀ * Q⁻¹
  have hQ : Q ∈ symplecticComplexCompact (I := Fin n) := by
    change MixedCartanCoordinates.complexifyGroup (splitFlagSignChange ε) ∈ _
    rw [← wallSignCompactPoint_matrix]
    exact (compactSymplecticDefiningPoints n a).property
  have hX₀ : X₀ ∈ symplecticComplexCompact (I := Fin n) :=
    (mem_symplecticComplexCompact_iff X₀).mpr (lemma47SplitCompactPointsEquiv y p.ofConv).property.2.1
  have hX₁ : X₁.val.transpose * X₁.val = 1 :=
    (mem_symplecticComplexCompact_iff X₁).mp
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ hQ hX₀) (Subgroup.inv_mem _ hQ))
  have hconj : Q.val * Matrix.diagonal (fun i ↦ ((w y i : ℝ) : ℂ)) * (Q⁻¹).val =
      Matrix.diagonal (fun i ↦ ((w z i : ℝ) : ℂ)) := by
    have h₀ : a₀.val * Matrix.diagonal (w y) * a₀⁻¹.val = Matrix.diagonal (w z) := by
      rw [show a₀.val * Matrix.diagonal (w y) = Matrix.diagonal (w z) * a₀.val from
        splitFlagSignChange_diagonal ε y, Matrix.mul_assoc,
        show a₀.val * a₀⁻¹.val = 1 from congrArg Subtype.val (mul_inv_cancel a₀), Matrix.mul_one]
    have h := congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
      X.map (algebraMap ℝ ℂ)) h₀
    have hi : (Q⁻¹).val = a₀⁻¹.val.map (algebraMap ℝ ℂ) := by
      rw [← map_inv (MixedCartanCoordinates.complexifyGroup (I := Fin n))]
      rfl
    rw [hi]
    change a₀.val.map (algebraMap ℝ ℂ) * Matrix.diagonal (fun i ↦ ((w y i : ℝ) : ℂ)) *
      a₀⁻¹.val.map (algebraMap ℝ ℂ) = _
    change a₀.val.map (algebraMap ℝ ℂ) *
        Matrix.diagonal (fun i ↦ algebraMap ℝ ℂ (w y i)) * a₀⁻¹.val.map (algebraMap ℝ ℂ) =
      Matrix.diagonal (fun i ↦ algebraMap ℝ ℂ (w z i))
    simpa only [Matrix.map_mul, Matrix.diagonal_map (map_zero (algebraMap ℝ ℂ)), Function.comp_apply] using h
  have hdiag (d : Fin n → ℝ) :
      (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d)).val.map
        (algebraMap ℂ ℂ) = Matrix.diagonal (fun i ↦ ((w d i : ℝ) : ℂ)) := by
    rw [lemma47ComplexSplitElement_matrix]
    ext i j
    simp
  have hXc := (lemma47SplitCompactPointsEquiv y p.ofConv).property.2.2
  change Commute X ((symplecticComplexification
    ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement y)).val.map (algebraMap ℂ ℂ)) at hXc
  rw [hdiag y] at hXc
  have hc : Commute X₁.val ((symplecticComplexification
    ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement z)).val.map (algebraMap ℂ ℂ)) := by
    rw [hdiag z, ← hconj]
    change Commute (Q.val * X * (Q⁻¹).val)
      (Q.val * Matrix.diagonal (fun i ↦ ((w y i : ℝ) : ℂ)) * (Q⁻¹).val)
    let d := Matrix.diagonal (fun i ↦ ((w y i : ℝ) : ℂ))
    have hQ' : (Q⁻¹).val * Q.val = 1 := congrArg Subtype.val (inv_mul_cancel Q)
    show (Q.val * X * (Q⁻¹).val) * (Q.val * d * (Q⁻¹).val) =
      (Q.val * d * (Q⁻¹).val) * (Q.val * X * (Q⁻¹).val)
    calc
      _ = Q.val * (X * (((Q⁻¹).val * Q.val) * d)) * (Q⁻¹).val := by noncomm_ring
      _ = Q.val * (d * (((Q⁻¹).val * Q.val) * X)) * (Q⁻¹).val := by
        rw [hQ', Matrix.one_mul, Matrix.one_mul, hXc.eq]
      _ = _ := by noncomm_ring
  let Qz : ((B z) →ₐ[ℂ] ℂ) ≃ lemma47SplitCompactMatrixPoints z ℂ :=
    lemma47SplitCompactPointsEquiv z
  let qz : lemma47SplitCompactMatrixPoints z ℂ := ⟨X₁.val, X₁.property, hX₁, hc⟩
  let p' := Qz.symm qz
  have hMatrix (u : Fin n → ℝ) (b : WithConv ((B u) →ₐ[ℂ] ℂ)) :
      ((compactSymplecticDefiningPoints n (BialgHom.mapDomain (r u) b)).val).val =
        (lemma47SplitCompactPointsEquiv u b.ofConv).val := by
    rw [compactSymplecticDefiningPoints_matrix, lemma47SplitCompactPointsEquiv_matrix,
      ← lemma47SplitCompactComplexGenericMatrix_restriction, Matrix.map_map]
    rfl
  refine ⟨toConv p',compactSymplecticDefiningPoints_injective n ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [hMatrix]
  change (Qz p').val =
    ((compactSymplecticDefiningPoints n (a * BialgHom.mapDomain (r y) p * a⁻¹)).val).val
  have hqz : Qz p' = qz := Qz.apply_symm_apply qz
  rw [hqz, map_mul (compactSymplecticDefiningPoints n), map_mul (compactSymplecticDefiningPoints n),
    map_inv (compactSymplecticDefiningPoints n)]
  change Q.val * X * (Q⁻¹).val = ((compactSymplecticDefiningPoints n a).val).val *
    ((compactSymplecticDefiningPoints n (BialgHom.mapDomain (r y) p)).val).val *
    (((compactSymplecticDefiningPoints n a).val)⁻¹).val
  rw [hMatrix, wallSignCompactPoint_matrix]

theorem exists_wallAbsoluteCompactPoint (y : Fin n → ℝ)
    (p : WithConv ((B y) →ₐ[ℂ] ℂ)) :
    let z := fun i ↦ |y i|
    let a := wallSignCompactPoint (fun i ↦ decide (y i < 0))
    ∃ p' : WithConv ((B z) →ₐ[ℂ] ℂ),
      BialgHom.mapDomain (r z) p' = a * BialgHom.mapDomain (r y) p * a⁻¹ := by
  have h : (fun i ↦ if decide (y i < 0) then -y i else y i) = fun i ↦ |y i| := by
    funext i
    by_cases hi : y i < 0
    · simp [hi,abs_of_neg hi]
    · simp [hi,abs_of_nonneg (le_of_not_gt hi)]
  exact h ▸ exists_wallTurnedCompactPoint y (fun i ↦ decide (y i < 0)) p

end ClassicalFPP.SectionFour

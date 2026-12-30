import ClassicalFPP.SectionFourLemma47
import ClassicalFPP.SectionFourLemma47Holomorphic
import ClassicalFPP.OriginalCompactHighestGrading
import ClassicalFPP.SectionFourOriginalMatrixHighest
import ClassicalFPP.SectionFourOriginalTensorDifferential

/-! The compact restriction bound for the original rational compact types. -/

noncomputable section
open LieAlgebra LieModule ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n R j b m : ℕ}

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
local instance :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_complexification

local notation "I" => Fin (n + 1)
local notation "M" => Matrix I I ℂ
local notation "W" => symmetricMatrices I
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "ρ" => originalCompactMatrixAction (n + 1)
local notation "V" δ => (Fin (δ).dim → ℂ)
local notation "λW" μ => matrixRowWeight (n + 1) (fun i ↦ ((μ i : ℤ) : ℂ))

local instance (δ : CompactType A₀) : LieRingModule M (V δ) :=
  LieRingModule.compLieHom (V δ) (ρ δ.action)
local instance (δ : CompactType A₀) : LieModule ℂ M (V δ) :=
  LieModule.compLieHom (V δ) (ρ δ.action)
local instance (δ : CompactType A₀) : LieModule.IsIrreducible ℂ M (V δ) :=
  originalCompactType_matrixLieIrreducible_algebraic n
    (compactCoordinateAlgebraicPointsSeparate (n + 1)) δ (compactOriginalCoordinate_connected (n + 1))

local instance : LieRingModule M W := LieRingModule.compLieHom W symmetricMatrixLieHom
local instance : LieModule ℂ M W := LieModule.compLieHom W symmetricMatrixLieHom

private theorem original_highest_vector (δ : CompactType A₀) (μ : I → ℤ)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))) :
    ∃ v : V δ, IsHighestWeightVector (matrixDiagonalLie (n + 1))
      (matrixUpperStrictLie (n + 1)) (λW μ) v := by
  obtain ⟨v, hv, hvD, hvE⟩ := originalCompactType_matrixHighestWeight δ μ hδ
  refine ⟨v, hv, (mem_weightSpace _ _).mpr (fun H ↦ ?_), fun X hX ↦ ?_⟩
  · change ρ δ.action (H : M) v = _
    have he := hvD H.val.diag
    rw [H.property.diagonal_diag] at he
    exact he
  · apply matrix_positive_annihilates_of_units v (fun i j hij ↦ hvE i j hij)
      (⟨X, hX⟩ : matrixUpperStrictLie (n + 1))

/-- Every nonzero linear map out of an original compact type is nonzero on
some integral diagonal weight vector. -/
theorem lemma47_original_map_detects_diagonal_weight
    {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (δ : CompactType A₀) (μ : I → ℤ)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (f : (V δ) →ₗ[ℂ] Z) (hf : f ≠ 0) :
    ∃ (β : I → ℤ) (z : V δ), f z ≠ 0 ∧
      ∀ H : matrixDiagonalLie (n + 1),
        ρ δ.action (H : M) z = (λW β) H • z := by
  obtain ⟨v, hv, hvD, hvE⟩ := originalCompactType_matrixHighestWeight δ μ hδ
  have htop := matrix_iSup_integral_weightSpace_eq_top μ v hv (fun H ↦ by
    have h := hvD H.val.diag
    rw [H.property.diagonal_diag] at h
    exact h) (fun i j hij ↦ hvE i j hij)
  by_contra! hn
  apply hf
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← htop]
  apply iSup_le
  intro β z hz
  apply LinearMap.mem_ker.mpr
  by_contra h
  obtain ⟨H, hH⟩ := hn β z h
  exact hH ((mem_weightSpace _ _).mp hz H)

/-- The diagonal weight condition can be tested on the diagonal matrix
units of the original compact Lie algebra. -/
theorem lemma47_original_diagonal_units_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    (c : RationalRepresentation A₀ E) (β : I → ℤ) (v : E) :
    (∀ H : matrixDiagonalLie (n + 1), ρ c (H : M) v = (λW β) H • v) ↔
      ∀ i, ρ c (Matrix.single i i (1 : ℂ)) v = (β i : ℂ) • v := by
  constructor
  · intro h i
    let H := matrixDiagonalParameter (n + 1) (Pi.single i 1)
    have hH : H.val = Matrix.single i i (1 : ℂ) := by
      change Matrix.diagonal (Pi.single i (1 : ℂ)) = _
      ext u t
      by_cases he : u = t
      · subst t
        simp [Matrix.single_apply, Pi.single_apply, eq_comm]
      · have hn : i = u → i ≠ t := fun hu ht ↦ he (hu.symm.trans ht)
        simpa [Matrix.diagonal_apply_ne _ he, Matrix.single_apply] using hn
    have hRow : (λW β) H = (β i : ℂ) := by
      change (∑ l, (β l : ℂ) * Matrix.diagonal (Pi.single i (1 : ℂ) : I → ℂ) l l) = _
      simp [Pi.single_apply, mul_ite]
    have he := h H
    rw [hH, hRow] at he
    exact he
  · intro h H
    have hdiag : Matrix.diagonal H.val.diag = H.val := H.property.diagonal_diag
    change ρ c H.val v = (∑ i, (β i : ℂ) * H.val i i) • v
    have he (i : I) : ρ c (Matrix.single i i (H.val i i)) v = ((β i : ℂ) * H.val i i) • v := by
      rw [show Matrix.single i i (H.val i i) = H.val i i • Matrix.single i i (1 : ℂ) by simp,
        map_smul, LinearMap.smul_apply, h i, smul_smul, mul_comm]
    nth_rw 1 [← hdiag, ← Matrix.sum_single_eq_diagonal]
    rw [map_sum, LinearMap.sum_apply]
    simp only [Matrix.diag_apply, he, Finset.sum_smul]

/-- The original rational compact type admits just the original diagonal
weight among those compatible with the inducing factors. In the prescribed
block order that weight has a one-dimensional weight space. -/
theorem lemma47_original_source_product_weight
    (δ : CompactType A₀) (A : ℤ) (k : Fin R → ℕ)
    (e₀ e : EnlargedCompactWeight.Coordinates R j b m ≃ I)
    (μ : I → ℤ) (hμ : ∀ i, μ i = (EnlargedCompactWeight.original A k).row (e₀.symm i))
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))) :
    (∀ w : EnlargedCompactWeight R j b m, w.Compatible A k →
      HasDiagonalWeight (V δ) (fun i ↦ w.row (e.symm i)) →
      w = EnlargedCompactWeight.original A k) ∧
    Module.finrank ℂ (weightSpace (V δ)
      ((λW (fun i ↦ (EnlargedCompactWeight.original A k).row (e.symm i))) :
        matrixDiagonalLie (n + 1) → ℂ)) = 1 := by
  obtain ⟨v, hv⟩ := original_highest_vector δ μ hδ
  exact ⟨fun w hfit hw ↦ lemma47_source_product_weight A k e₀ μ hμ v hv w hfit e hw,
    lemma47_source_extremal_weight A k e₀ e μ hμ v hv⟩

private theorem original_target_highest_weight_vectors
    (δ τ : CompactType A₀) (d : RationalRepresentation A₀ W)
    (hd : ρ d = symmetricMatrixLieHom) (hocc : τ.Occurs (compactPieriTensorCoaction δ d))
    (μ ν : I → ℤ)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (hτ : (D).IsHighestWeight τ (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ)))) :
    ∃ (v : V δ) (t : (V δ) ⊗[ℂ] W) (u : V τ),
      IsHighestWeightVector (matrixDiagonalLie (n + 1)) (matrixUpperStrictLie (n + 1)) (λW μ) v ∧
      IsHighestWeightVector (matrixDiagonalLie (n + 1)) (matrixUpperStrictLie (n + 1)) (λW ν) t ∧
      IsHighestWeightVector (matrixDiagonalLie (n + 1)) (matrixUpperStrictLie (n + 1)) (λW ν) u := by
  obtain ⟨v, hv⟩ := original_highest_vector δ μ hδ
  obtain ⟨u, hu⟩ := original_highest_vector τ ν hτ
  obtain ⟨f, hf⟩ := hocc
  letI := τ.action
  letI := compactPieriTensorCoaction δ d
  let J : MatrixTensorIntertwiner (ρ δ.action) (ρ d) (ρ τ.action) :=
    { toLinearMap := f.toLinearMap
      intertwines := by
        intro Y x
        have hx := differential_natural (originalCompactTangentEquiv (n + 1)
          ((originalNativeCompactLieEquiv (n + 1)).symm Y)) f x
        have he := hx.symm
        change f.toLinearMap (ρ τ.action Y x) =
          ρ (compactPieriTensorCoaction δ d) Y (f.toLinearMap x) at he
        rw [originalCompactPieriTensor_matrixAction, matrixTensorLieHom_apply] at he
        exact he }
  have hinj := J.injective_of_irreducible
    (matrixActionIrreducible_of_lie _ (inferInstance : LieModule.IsIrreducible ℂ M (V τ))) hf
  have hJ (Y : M) (x : V τ) : J.toLinearMap ⁅Y, x⁆ = ⁅Y, J.toLinearMap x⁆ := by
    have hx := J.intertwines Y x
    change f.toLinearMap (ρ τ.action Y x) =
      matrixTensorOperator (ρ δ.action) (ρ d) Y (f.toLinearMap x) at hx
    rw [hd, ← matrixTensorLieHom_apply] at hx
    exact hx
  let t := J.toLinearMap u
  have ht : IsHighestWeightVector (matrixDiagonalLie (n + 1))
      (matrixUpperStrictLie (n + 1)) (λW ν) t := by
    refine ⟨fun h ↦ hu.1 (hinj (h.trans (map_zero _).symm)),
      (mem_weightSpace _ _).mpr (fun H ↦ ?_), fun X hX ↦ ?_⟩
    · have hx := (mem_weightSpace _ _).mp hu.2.1 H
      change ⁅(H : M), u⁆ = _ at hx
      change ⁅(H : M), J.toLinearMap u⁆ = _
      rw [← hJ, hx, map_smul]
    · change ⁅X, J.toLinearMap u⁆ = _
      rw [← hJ, hu.2.2 X hX, map_zero]
  exact ⟨v, t, u, hv, ht, hu⟩

/-- The positive-level restriction in the original rational compact
representation. The diagonal weight is taken in the native compact
matrix coordinates. -/
theorem lemma47_original_target_product_weight
    (δ τ : CompactType A₀) (d : RationalRepresentation A₀ W)
    (hd : ρ d = symmetricMatrixLieHom) (hocc : τ.Occurs (compactPieriTensorCoaction δ d))
    (A : ℤ) (k : Fin R → ℕ) (e₀ : EnlargedCompactWeight.Coordinates R j b m ≃ I)
    (μ ν : I → ℤ) (hμ : ∀ i, μ i = (EnlargedCompactWeight.original A k).row (e₀.symm i))
    (hμdom : Antitone μ) (hνdom : Antitone ν) (hcap : ∀ i, ν i ≤ A + 1)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (hτ : (D).IsHighestWeight τ (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))))
    (w : EnlargedCompactWeight R j b m) (hfit : w.Compatible A k)
    (e : EnlargedCompactWeight.Coordinates R j b m ≃ I)
    (hw : HasDiagonalWeight (V τ) (fun i ↦ w.row (e.symm i))) :
    w.RaisedOnce A k := by
  obtain ⟨v, t, u, hv, ht, hu⟩ := original_target_highest_weight_vectors δ τ d hd hocc μ ν hδ hτ
  exact lemma47_target_product_weight A k e₀ μ ν hμ hμdom hνdom hcap v hv t ht u hu w hfit e hw

/-- The ambient coordinate and pair bounds also apply to the highest
weights of the compact product constituents. -/
theorem lemma47_original_target_product_caps
    (δ τ : CompactType A₀) (d : RationalRepresentation A₀ W)
    (hd : ρ d = symmetricMatrixLieHom) (hocc : τ.Occurs (compactPieriTensorCoaction δ d))
    (A : ℤ) (μ ν : I → ℤ) (hμ : ∀ i, μ i ≤ A)
    (hμdom : Antitone μ) (hνdom : Antitone ν) (hcap : ∀ i, ν i ≤ A + 1)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (hτ : (D).IsHighestWeight τ (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))))
    (w : EnlargedCompactWeight R j b m)
    (e : EnlargedCompactWeight.Coordinates R j b m ≃ I)
    (hw : HasDiagonalWeight (V τ) (fun i ↦ w.row (e.symm i))) :
    (∀ i, w.row i ≤ A + 1) ∧ ∀ i j, i ≠ j → w.row i + w.row j ≤ 2 * A + 1 := by
  obtain ⟨v, t, u, hv, ht, hu⟩ := original_target_highest_weight_vectors δ τ d hd hocc μ ν hδ hτ
  obtain ⟨C, hC, hwC, hflat⟩ := symmetricSquare_highestWeight_matrix μ ν hμdom v hv.1
    (fun H ↦ (mem_weightSpace _ _).mp hv.2.1 H)
    (fun i j hij ↦ hv.2.2 _ (lemma47_upperSingle_mem i j hij)) t ht
  have hp := (symmetricSquare_highestWeight_bounds A μ ν hμ hνdom hcap C hC hwC hflat).2
  exact (lemma47_productWeight_bounds ν u hu (A + 1) (2 * A + 1) hcap hp w e hw).2

end ClassicalFPP.SectionFour


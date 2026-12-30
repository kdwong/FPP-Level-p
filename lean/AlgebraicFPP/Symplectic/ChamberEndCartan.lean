import AlgebraicFPP.Symplectic.ChamberEndCoordinates

/-! The local total Cartan element and the central character on the complement. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n m : ℕ}

abbrev endComplementPair (m : ℕ) (a : QuaternionicOrdinaryChamber (n + 1)) :=
  ∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin (n + 1))),
    ((minusculeDiagonal (Pi.single (j.castAdd m) (1 : ℂ))).val,
      (minusculeDiagonal (Pi.single j (1 : ℂ))).val)

abbrev endLocalTotalPair (m : ℕ) (a : QuaternionicOrdinaryChamber (n + 1)) :=
  (((minusculeDiagonal (fun _ : Fin ((n + 1) + m) ↦ (1 : ℂ))).val,
    (minusculeDiagonal (fun _ : Fin (n + 1) ↦ (1 : ℂ))).val) - (endComplementPair m) a)

theorem hEndErasedSum {V : Type} [AddCommGroup V]
    (a : QuaternionicOrdinaryChamber (n + 1)) (f : Fin (n + 1) → V) :
    (∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin (n + 1))), f j) =
      ∑ k : Fin n, f (a.1.symm k.succ) := by
  have he := a.1.symm.sum_comp f
  rw [Fin.sum_univ_succ] at he
  apply add_left_cancel (a := f (a.1.symm 0))
  exact (add_comm _ _).trans ((Finset.sum_erase_add _ _ (Finset.mem_univ _)).trans he.symm)

theorem hEndDiagonalSum {I : Type} [Fintype I] [DecidableEq I] :
    (∑ i : I, (minusculeDiagonal (Pi.single i (1 : ℂ))).val) =
      (minusculeDiagonal (fun _ : I ↦ (1 : ℂ))).val := by
  change (∑ i : I, symplecticLevi (Matrix.diagonal (Pi.single i (1 : ℂ)))) =
    symplecticLevi (Matrix.diagonal (fun _ : I ↦ (1 : ℂ)))
  rw [← map_sum]
  apply congrArg symplecticLevi
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.sum_apply, Matrix.diagonal_apply, Pi.single_apply]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply, hij]

theorem hEndComplementFullBlock (a : QuaternionicOrdinaryChamber (n + 1)) :
    (endComplementPair m) a = (endTensorComplementHom m) a
      ((minusculeDiagonal (fun _ : Fin n ↦ (1 : ℂ))).val,
        (minusculeDiagonal (fun _ : Fin n ↦ (1 : ℂ))).val) := by
  have hsingle (k : Fin n) :
      ((minusculeDiagonal (Pi.single ((a.1.symm k.succ).castAdd m) (1 : ℂ))).val,
        (minusculeDiagonal (Pi.single (a.1.symm k.succ) (1 : ℂ))).val) =
          (endTensorComplementHom m) a
            ((minusculeDiagonal (Pi.single k (1 : ℂ))).val,
              (minusculeDiagonal (Pi.single k (1 : ℂ))).val) := by
    have hp : ((quaternionicFirstEndPositiveIndices n m).trans
        ((positiveChamberPermutation m) a).symm) (.inr k) = (a.1.symm k.succ).castAdd m := by
      change ((positiveChamberPermutation m) a).symm
        (quaternionicFirstEndPositiveIndices n m (.inr k)) = _
      apply ((positiveChamberPermutation m) a).injective
      rw [Equiv.apply_symm_apply, quaternionicFirstEndPositiveIndices_complement,
        hPositiveChamberPermutationLine, Equiv.apply_symm_apply]
    have hn : ((quaternionicFirstEndNegativeIndices n).trans a.1.symm) (.inr k) =
        a.1.symm k.succ := by
      change a.1.symm (quaternionicFirstEndNegativeIndices n (.inr k)) = _
      rw [quaternionicFirstEndNegativeIndices_complement]
    apply Prod.ext
    · exact ((hEndComplementSingleBlock ((quaternionicFirstEndPositiveIndices n m).trans
        ((positiveChamberPermutation m) a).symm) k).trans
          (congrArg (fun u ↦ (minusculeDiagonal (Pi.single u (1 : ℂ))).val) hp)).symm
    · exact ((hEndComplementSingleBlock ((quaternionicFirstEndNegativeIndices n).trans a.1.symm) k).trans
        (congrArg (fun u ↦ (minusculeDiagonal (Pi.single u (1 : ℂ))).val) hn)).symm
  change (∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin (n + 1))),
    ((minusculeDiagonal (Pi.single (j.castAdd m) (1 : ℂ))).val,
      (minusculeDiagonal (Pi.single j (1 : ℂ))).val)) = _
  rw [hEndErasedSum]
  simp_rw [hsingle]
  rw [← map_sum]
  congr 1
  apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum, hEndDiagonalSum]

theorem hEndComplementCommutes (a : QuaternionicOrdinaryChamber (n + 1))
    (X : (endTensorLocalLie m) a) : ⁅(endComplementPair m) a, X.val⁆ = 0 := by
  obtain ⟨Y, hY⟩ := X.property
  rw [hEndComplementFullBlock, ← hY]
  exact hEndTensorBlockCommutes (m := m) a _ Y

theorem hEndFullCartanBlocks (a : QuaternionicOrdinaryChamber (n + 1)) :
    (endTensorLocalHom m) a
        ((minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val,
          (minusculeDiagonal (fun _ : Fin 1 ↦ (1 : ℂ))).val) +
      (endTensorComplementHom m) a
        ((minusculeDiagonal (fun _ : Fin n ↦ (1 : ℂ))).val,
          (minusculeDiagonal (fun _ : Fin n ↦ (1 : ℂ))).val) =
        ((minusculeDiagonal (fun _ : Fin ((n + 1) + m) ↦ (1 : ℂ))).val,
          (minusculeDiagonal (fun _ : Fin (n + 1) ↦ (1 : ℂ))).val) := by
  have total {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype K] [DecidableEq K] (e : I ⊕ J ≃ K) :
      symplecticCoordinateLieEquiv e (quaternionicCompactBlockLieHom I J
        ((minusculeDiagonal (fun _ : I ↦ (1 : ℂ))).val, 0)) +
      symplecticCoordinateLieEquiv e (quaternionicCompactBlockLieHom I J
        (0, (minusculeDiagonal (fun _ : J ↦ (1 : ℂ))).val)) =
      (minusculeDiagonal (fun _ : K ↦ (1 : ℂ))).val := by
    rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add,
      quaternionicCompactBlocks_diagonal, symplecticCoordinateLieEquiv_diagonal]
    apply congrArg (fun d ↦ (minusculeDiagonal d).val)
    funext j
    cases e.symm j <;> rfl
  exact Prod.ext
    (total ((quaternionicFirstEndPositiveIndices n m).trans ((positiveChamberPermutation m) a).symm))
    (total ((quaternionicFirstEndNegativeIndices n).trans a.1.symm))

theorem hEndLocalTotalOriginal (a : QuaternionicOrdinaryChamber (n + 1)) :
    (endLocalTotalPair m) a = (endTensorLocalHom m) a
      ((minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val,
        (minusculeDiagonal (fun _ : Fin 1 ↦ (1 : ℂ))).val) := by
  change _ - (endComplementPair m) a = _
  apply sub_eq_iff_eq_add.mpr
  rw [hEndComplementFullBlock]
  exact (hEndFullCartanBlocks (m := m) a).symm

theorem hEndPositiveTotalCubic (a : QuaternionicOrdinaryChamber (n + 1)) :
    let X := (endTensorPositiveBlocks m) a
      ((minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val, 0)
    X.val * X.val * X.val = X.val := by
  intro X
  let C := symplecticCoordinateReindex (S := ℂ) ((quaternionicFirstEndPositiveIndices n m).trans
    ((positiveChamberPermutation m) a).symm)
  let B := quaternionicCompactBlockCoordinates (Fin (1 + m)) (Fin n)
  let H := (minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val
  let M := Matrix.fromBlocks H.val 0 0
    (0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
  change C (B.symm M) * C (B.symm M) * C (B.symm M) = C (B.symm M)
  rw [← map_mul, ← map_mul]
  apply congrArg C
  rw [← map_mul, ← map_mul]
  apply congrArg B.symm
  have hdiagonal : Matrix.diagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ)) = 1 := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  simp [M, H, minusculeDiagonal, symplecticLevi, symplecticLeviMatrix,
    hdiagonal, Matrix.fromBlocks_multiply]

end ClassicalFPP.SectionFive.Chamber

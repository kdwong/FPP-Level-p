import ClassicalFPP.SectionSixOriginalRootRestriction
import ClassicalFPP.SectionSixSignatureLevels

/-! Full Cartan roots as paired coordinate differences. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

def pairedWeightDifferences {J V : Type*} [AddCommGroup V] (opp : J → J) (w : J → V) : Set V :=
  {ν | ∃ i j, i ≠ opp j ∧ ν ≠ 0 ∧ ν = w i - w j}

theorem pairedWeightDifferences_reindex {J K V : Type*} [AddCommGroup V]
    (opp : J → J) (op' : K → K) (e : J ≃ K) (hop : ∀ i, e (opp i) = op' (e i))
    (w : J → V) (w' : K → V) (hw : ∀ i, w' (e i) = w i) :
    pairedWeightDifferences opp w = pairedWeightDifferences op' w' := by
  ext ν
  constructor
  · rintro ⟨i, j, hij, hν, he⟩
    refine ⟨e i, e j, ?_, hν, ?_⟩
    · intro h
      exact hij (e.injective (h.trans (hop j).symm))
    · simpa only [hw] using he
  · rintro ⟨i, j, hij, hν, he⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    refine ⟨i, j, ?_, hν, ?_⟩
    · intro h
      exact hij (by rw [h, hop])
    · simpa only [hw] using he

theorem range_root_of_paired_matrix_equiv {M J : Type*} [LieRing M] [LieAlgebra ℂ M]
    [FiniteDimensional ℂ M] [Fintype J] [DecidableEq J]
    (h : LieSubalgebra ℂ M) [h.IsCartanSubalgebra]
    (opp : J → J) (ho : Function.Involutive opp)
    (F : M ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (w : J → Module.Dual ℂ h) (hdiag : ∀ T : h, (F T.val).val = Matrix.diagonal (fun i ↦ w i T)) :
    Set.range (fun α : h.root ↦ α.val.toLinear) = pairedWeightDifferences opp w := by
  have he := compactRoot_range_eq_matrix_differences h opp ho (fun _ ↦ true) F.toLieHom F.injective w hdiag
    (fun X ↦ by ext i j; simp [matrixTheta, rowSign])
    (fun i j _ ↦ ⟨F.symm (orthogonalPairingRootVector opp ho i j), F.apply_symm_apply _⟩)
  rw [he]
  ext ν
  constructor
  · rintro ⟨i, j, _, hij, hn, hv⟩
    exact ⟨i, j, hij, hn, hv⟩
  · rintro ⟨i, j, hij, hn, hv⟩
    exact ⟨i, j, rfl, hij, hn, hv⟩

variable (E I F K : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

theorem signaturePlaneReorder_opposite (i : (E ⊕ F) ⊕ ((I ⊕ K) ⊕ (I ⊕ K))) :
    signaturePlaneReorder E I F K (compactRowOpposite (E ⊕ F) (I ⊕ K) i) =
      orthogonalCompactOpposite E I F K (signaturePlaneReorder E I F K i) := by
  rcases i with (e | f) | (i | k) | (i | k) <;> rfl

theorem signature_all_row_root_differences {V : Type*} [AddCommGroup V] (e : I ⊕ K → V) :
    pairedWeightDifferences (orthogonalCompactOpposite E I F K)
      (signatureCartanWeight (fun i ↦ e (.inl i)) (fun k ↦ e (.inr k))) =
        compactRowCoordinateRoots (E ⊕ F) e := by
  have he := pairedWeightDifferences_reindex (compactRowOpposite (E ⊕ F) (I ⊕ K))
    (orthogonalCompactOpposite E I F K) (signaturePlaneReorder E I F K)
    (signaturePlaneReorder_opposite E I F K) (compactRowCartanWeight e)
    (signatureCartanWeight (fun i ↦ e (.inl i)) (fun k ↦ e (.inr k)))
    (by rintro ((e | f) | ((i | k) | (i | k))) <;> rfl)
  rw [← he]
  exact compactRow_matrix_root_differences e

end ClassicalFPP.SectionSix

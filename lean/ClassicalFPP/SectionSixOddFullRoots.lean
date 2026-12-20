import ClassicalFPP.SectionSixOddPairing

/-! The actual odd-odd full roots in the original normalized Cartan dual basis. -/

noncomputable section
open Matrix LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option maxHeartbeats 200000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

section Merged
variable (E I F K : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

theorem signaturePairingMatrix_merged :
    Matrix.reindexAlgEquiv ℂ ℂ (signaturePlaneReorder E I F K).symm
      (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)) =
        orthogonalPairingMatrix (compactRowOpposite (E ⊕ F) (I ⊕ K)) := by
  ext i j
  change (if orthogonalCompactOpposite E I F K (signaturePlaneReorder E I F K i) =
      signaturePlaneReorder E I F K j then (1 : ℂ) else 0) =
    (if compactRowOpposite (E ⊕ F) (I ⊕ K) i = j then 1 else 0)
  simp only [← signaturePlaneReorder_opposite, (signaturePlaneReorder E I F K).injective.eq_iff]

def signatureMergedPairedLieEquiv :
    skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (compactRowOpposite (E ⊕ F) (I ⊕ K))) :=
  (skewAdjointMatricesLieSubalgebraEquivTranspose _
    (Matrix.reindexAlgEquiv ℂ ℂ (signaturePlaneReorder E I F K).symm)
    (by intro X; ext i j; rfl)).trans
    (LieEquiv.ofEq _ _ (by rw [signaturePairingMatrix_merged]))

theorem signatureMergedPairedLieEquiv_val
    (X : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K))) :
    (signatureMergedPairedLieEquiv E I F K X).val =
      Matrix.reindexAlgEquiv ℂ ℂ (signaturePlaneReorder E I F K).symm X.val := rfl

end Merged

section OddMatrices
universe v
variable (S I K : Type v) [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype K] [DecidableEq K]

theorem signatureOddCartan_merged [Subsingleton S] (t : I ⊕ K → ℂ) (u : S × S → ℂ) :
    Matrix.reindexAlgEquiv ℂ ℂ (signaturePlaneReorder S I S K).symm
      (Matrix.diagonal (signatureCartanDiagonalCoordinate t) + signatureUnpairedCrossMatrix u) =
        Matrix.fromBlocks (complexPairSkew S (fun s ↦ u (s, s))) 0 0
          (complexPairDiagonal (I ⊕ K) t) := by
  change (Matrix.diagonal (signatureCartanDiagonalCoordinate t) +
      signatureUnpairedCrossMatrix u).submatrix
    (signaturePlaneReorder S I S K) (signaturePlaneReorder S I S K) = _
  ext ((s | s) | ((i | k) | (i | k))) ((s' | s') | ((i' | k') | (i' | k')))
  all_goals
    simp [Matrix.submatrix_apply, Matrix.add_apply,
      signaturePlaneReorder, Matrix.diagonal_apply, Matrix.fromBlocks,
      signatureCartanDiagonalCoordinate, signatureCartanWeight, compactRowCartanWeight,
      signatureUnpairedCrossMatrix, complexPairSkew, complexPairDiagonal]
  all_goals
    rename_i s s'
    obtain rfl : s' = s := Subsingleton.elim _ _
    simp [Matrix.diagonal_apply]

def signatureOddPairedComplexificationEquiv :
    (ℂ ⊗[ℝ] SignatureRealLieAlgebra S I S K) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (pairedSumOpposite S (I ⊕ K))) :=
  (signaturePairedComplexificationEquiv S I S K).trans
    ((signatureMergedPairedLieEquiv S I S K).trans (pairedSumLieEquiv S (I ⊕ K)))

theorem signatureOddPairedComplexificationEquiv_val (X : ℂ ⊗[ℝ] SignatureRealLieAlgebra S I S K) :
    (signatureOddPairedComplexificationEquiv S I K X).val =
      pairedSumBasisInverse S (I ⊕ K) *
        Matrix.reindexAlgEquiv ℂ ℂ (signaturePlaneReorder S I S K).symm
          (signaturePairedComplexificationEquiv S I S K X).val * pairedSumBasis S (I ⊕ K) := by
  unfold signatureOddPairedComplexificationEquiv
  rw [LieEquiv.trans_apply, LieEquiv.trans_apply, pairedSumLieEquiv_val,
    signatureMergedPairedLieEquiv_val]

end OddMatrices

theorem compactRowCoordinateRoots_reindex {E I J V : Type*} [AddCommGroup V]
    (f : I ≃ J) (v : J → V) :
    compactRowCoordinateRoots E (v ∘ f) = compactRowCoordinateRoots E v := by
  rw [← compactRow_matrix_root_differences (v ∘ f), ← compactRow_matrix_root_differences v]
  exact pairedWeightDifferences_reindex (compactRowOpposite E I) (compactRowOpposite E J)
    ((Equiv.refl E).sumCongr (f.sumCongr f))
    (by rintro (e | i | i) <;> rfl) (compactRowCartanWeight (v ∘ f)) (compactRowCartanWeight v)
    (by rintro (e | i | i) <;> rfl)

def subsingletonProductEquiv (S : Type*) [Subsingleton S] : S ≃ S × S where
  toFun s := (s, s)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv p := Prod.ext rfl (Subsingleton.elim _ _)

def oddFullPlaneIndexEquiv (S I K : Type*) [Subsingleton S] :
    S ⊕ (I ⊕ K) ≃ (I ⊕ K) ⊕ (S × S) :=
  (Equiv.sumComm S (I ⊕ K)).trans ((Equiv.refl (I ⊕ K)).sumCongr (subsingletonProductEquiv S))

universe u
variable (S I K : Type u) [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype K] [DecidableEq K] [Subsingleton S]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra S I S K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra S I S K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra S I S K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra S I S K))
  (hθ : P.theta = signatureRealCartan S I S K)
  {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan S I S K P)

theorem signature_odd_fullCartan_matrix (T : Q.C.h) :
    (signatureOddPairedComplexificationEquiv S I K T.val).val = Matrix.diagonal
      (fun j ↦ pairedSumWeight S (I ⊕ K)
        (fun s ↦ signatureOriginalFullCartanDualBasis S I S K P hθ D Q C hD (.inr (s, s)))
        (fun p ↦ signatureOriginalFullCartanDualBasis S I S K P hθ D Q C hD (.inl p)) j T) := by
  rw [signatureOddPairedComplexificationEquiv_val,
    signaturePairedCompactCentralizer_reconstruct S I S K _
      (signature_bottomLayer_fullCartan_image S I S K P hθ D Q C hD T),
    signatureOddCartan_merged, pairedSumBasis_diagonalization]
  congr 1
  funext j
  rcases j with (s | s) | (p | p) <;>
    simp [pairedSumWeight, signatureOriginalFullCartanDualBasis_apply,
      signatureOriginalFullFunctionEquiv_plane, signatureOriginalFullFunctionEquiv_unpaired]

theorem signature_odd_full_root_range_reordered :
    Set.range (fun α : Q.C.h.root ↦ α.val.toLinear) =
      compactRowCoordinateRoots Empty
        (Sum.elim
          (fun s ↦ signatureOriginalFullCartanDualBasis S I S K P hθ D Q C hD (.inr (s, s)))
          (fun p ↦ signatureOriginalFullCartanDualBasis S I S K P hθ D Q C hD (.inl p))) := by
  rw [range_root_of_paired_matrix_equiv Q.C.h _ (pairedSumOpposite_involutive S (I ⊕ K))
    (signatureOddPairedComplexificationEquiv S I K)
    (pairedSumWeight S (I ⊕ K)
      (fun s ↦ signatureOriginalFullCartanDualBasis S I S K P hθ D Q C hD (.inr (s, s)))
      (fun p ↦ signatureOriginalFullCartanDualBasis S I S K P hθ D Q C hD (.inl p)))
    (signature_odd_fullCartan_matrix S I K P hθ D Q C hD)]
  exact pairedSum_root_differences S (I ⊕ K)
    (fun s ↦ signatureOriginalFullCartanDualBasis S I S K P hθ D Q C hD (.inr (s, s)))
    (fun p ↦ signatureOriginalFullCartanDualBasis S I S K P hθ D Q C hD (.inl p))

theorem signature_odd_full_root_range :
    Set.range (fun α : Q.C.h.root ↦ α.val.toLinear) =
      compactRowCoordinateRoots Empty (signatureOriginalFullCartanDualBasis S I S K P hθ D Q C hD) := by
  rw [signature_odd_full_root_range_reordered S I K P hθ D Q C hD]
  have hw : Sum.elim
      (fun s ↦ signatureOriginalFullCartanDualBasis S I S K P hθ D Q C hD (.inr (s, s)))
      (fun p ↦ signatureOriginalFullCartanDualBasis S I S K P hθ D Q C hD (.inl p)) =
    signatureOriginalFullCartanDualBasis S I S K P hθ D Q C hD ∘ oddFullPlaneIndexEquiv S I K := by
    funext p
    cases p <;> rfl
  rw [hw]
  exact compactRowCoordinateRoots_reindex (oddFullPlaneIndexEquiv S I K)
    (signatureOriginalFullCartanDualBasis S I S K P hθ D Q C hD)

end ClassicalFPP.SectionSix

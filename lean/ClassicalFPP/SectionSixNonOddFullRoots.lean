import ClassicalFPP.SectionSixFullRootDifferences

/-! Actual full roots in even-even and mixed orthogonal signature. -/

noncomputable section
open Matrix LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem signatureUnpairedCrossMatrix_eq_zero {E I F K : Type*} [IsEmpty (E × F)] (u : E × F → ℂ) :
    (signatureUnpairedCrossMatrix (I := I) (K := K) u) = 0 := by
  ext i j
  rcases i with (e | i | i) | (f | k | k) <;> rcases j with (e' | i' | i') | (f' | k' | k')
  all_goals first | rfl | exact isEmptyElim (e, f') | exact isEmptyElim (e', f)

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  [Subsingleton E] [Subsingleton F]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)
  {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

theorem signatureOriginalFullCartanDualBasis_apply (p : (I ⊕ K) ⊕ (E × F)) (T : Q.C.h) :
    signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD p T =
      signatureOriginalFullFunctionEquiv E I F K P hθ D Q C hD T p := by
  simp only [signatureOriginalFullCartanDualBasis, signatureOriginalFullCartanBasis,
    Basis.dualBasis_apply, Basis.ofEquivFun_repr_apply]

theorem signature_nonOdd_fullCartan_matrix [IsEmpty (E × F)] (T : Q.C.h) :
    (signaturePairedComplexificationEquiv E I F K T.val).val = Matrix.diagonal
      (fun j ↦ signatureCartanWeight
        (fun i ↦ signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD (.inl (.inl i)))
        (fun k ↦ signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD (.inl (.inr k))) j T) := by
  rw [signaturePairedCompactCentralizer_reconstruct E I F K _
    (signature_bottomLayer_fullCartan_image E I F K P hθ D Q C hD T),
    signatureUnpairedCrossMatrix_eq_zero, add_zero]
  congr 1
  funext j
  rcases j with (e | i | i) | (f | k | k) <;>
    simp [signatureCartanDiagonalCoordinate, signatureCartanWeight, compactRowCartanWeight,
      signatureOriginalFullCartanDualBasis_apply, signatureOriginalFullFunctionEquiv_plane]

theorem signature_nonOdd_full_root_range [IsEmpty (E × F)] :
    Set.range (fun α : Q.C.h.root ↦ α.val.toLinear) =
      compactRowCoordinateRoots (E ⊕ F)
        (fun p : I ⊕ K ↦ signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD (.inl p)) := by
  rw [range_root_of_paired_matrix_equiv Q.C.h _ (orthogonalCompactOpposite_involutive E I F K)
    (signaturePairedComplexificationEquiv E I F K)
    (signatureCartanWeight
      (fun i ↦ signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD (.inl (.inl i)))
      (fun k ↦ signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD (.inl (.inr k))))
    (signature_nonOdd_fullCartan_matrix E I F K P hθ D Q C hD)]
  exact signature_all_row_root_differences E I F K
    (fun p : I ⊕ K ↦ signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD (.inl p))

end ClassicalFPP.SectionSix

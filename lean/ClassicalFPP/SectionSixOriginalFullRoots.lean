import ClassicalFPP.SectionSixOddFullRoots

/-! A single original full-root formula in all four orthogonal parity cases. -/

noncomputable section
open Matrix LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem fullDualBasis_restrict_coordinates {I J H K : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup K] [Module ℂ K]
    (q : H ≃ₗ[ℂ] ((I → ℂ) × (J → ℂ))) (qc : K ≃ₗ[ℂ] (I → ℂ)) (i : K →ₗ[ℂ] H)
    (hi : ∀ T, q (i T) = (qc T, 0)) :
    let b := (Basis.ofEquivFun (q.trans (LinearEquiv.sumArrowLequivProdArrow I J ℂ ℂ).symm)).dualBasis
    let c := (Basis.ofEquivFun qc).dualBasis
    (∀ p, (b (.inl p)).comp i = c p) ∧ (∀ z, (b (.inr z)).comp i = 0) := by
  constructor
  · intro p
    ext T
    simp only [LinearMap.comp_apply, Basis.dualBasis_apply, Basis.ofEquivFun_repr_apply]
    change (q (i T)).1 p = qc T p
    rw [hi]
  · intro z
    ext T
    simp only [LinearMap.comp_apply, Basis.dualBasis_apply, Basis.ofEquivFun_repr_apply]
    change (q (i T)).2 z = 0
    rw [hi]
    rfl

theorem compactRowCoordinateRoots_congr_unpaired {E F I V : Type*} [AddCommGroup V]
    (v : I → V) (h : Nonempty E ↔ Nonempty F) :
    compactRowCoordinateRoots E v = compactRowCoordinateRoots F v := by
  simp only [compactRowCoordinateRoots, h]

section NonOdd
universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  [Subsingleton E] [Subsingleton F] [IsEmpty (E × F)]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)
  {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

omit [IsEmpty (E × F)] in
theorem signature_full_dualBasis_restrict_plane (p : I ⊕ K) :
    (signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD (.inl p)).comp C.includeCompact =
      signatureChosenCompactDualBasis E I F K P D hθ hD p := by
  exact (fullDualBasis_restrict_coordinates
    (signatureNormalizedFullCartanCoordinateEquiv E I F K P hθ D Q C hD)
    (signatureChosenCompactCartanEquiv E I F K P D hθ hD) C.includeCompact
    (signatureNormalizedFullCartanCoordinateEquiv_include E I F K P hθ D Q C hD)).1 p

omit [IsEmpty (E × F)] in
theorem signature_full_dualBasis_restrict_unpaired (z : E × F) :
    (signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD (.inr z)).comp C.includeCompact = 0 := by
  exact (fullDualBasis_restrict_coordinates
    (signatureNormalizedFullCartanCoordinateEquiv E I F K P hθ D Q C hD)
    (signatureChosenCompactCartanEquiv E I F K P D hθ hD) C.includeCompact
    (signatureNormalizedFullCartanCoordinateEquiv_include E I F K P hθ D Q C hD)).2 z

theorem signature_nonOdd_full_root_range_fullBasis :
    Set.range (fun α : Q.C.h.root ↦ α.val.toLinear) =
      compactRowCoordinateRoots (E ⊕ F) (signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD) := by
  rw [signature_nonOdd_full_root_range E I F K P hθ D Q C hD]
  exact compactRowCoordinateRoots_reindex (Equiv.sumEmpty (I ⊕ K) (E × F)).symm
    (signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD)

end NonOdd

section Parities
variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

theorem signature_original_full_root_range (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    Set.range (fun α : Q.C.h.root ↦ α.val.toLinear) =
      compactRowCoordinateRoots (Fin ((ε + δ) % 2))
        (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD) := by
  have he : ε = 0 ∨ ε = 1 := by omega
  have hd : δ = 0 ∨ δ = 1 := by omega
  rcases he with rfl | rfl <;> rcases hd with rfl | rfl
  · rw [signature_nonOdd_full_root_range_fullBasis (Fin 0) (Fin a) (Fin 0) (Fin b) P hθ D Q C hD]
    apply compactRowCoordinateRoots_congr_unpaired
    simp
  · rw [signature_nonOdd_full_root_range_fullBasis (Fin 0) (Fin a) (Fin 1) (Fin b) P hθ D Q C hD]
    apply compactRowCoordinateRoots_congr_unpaired
    simp
  · rw [signature_nonOdd_full_root_range_fullBasis (Fin 1) (Fin a) (Fin 0) (Fin b) P hθ D Q C hD]
    apply compactRowCoordinateRoots_congr_unpaired
    simp
  · rw [signature_odd_full_root_range (Fin 1) (Fin a) (Fin b) P hθ D Q C hD]
    apply compactRowCoordinateRoots_congr_unpaired
    change Nonempty Empty ↔ Nonempty (Fin 0)
    exact ⟨fun h ↦ Empty.elim h.some, fun h ↦ Fin.elim0 h.some⟩

end Parities
end ClassicalFPP.SectionSix

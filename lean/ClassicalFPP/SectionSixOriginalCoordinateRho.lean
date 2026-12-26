import ClassicalFPP.SectionSixOriginalCompactOrderRho
import ClassicalFPP.SectionSixSignedWeightCoordinates

/-! Real coordinates of the original half-sum in the compact chamber order. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem real_coordinate_eq_of_weight_expansion {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (e : Basis I ℂ V) (η : V →+ ℝ) {n : ℕ} (f : Fin n ≃ I)
    (x : I → ℝ) (t : Fin n → ℝ)
    (hx : realCoordinateWeightMap e x = ∑ i, (t i : ℂ) • nonnegativeHeightBasis e η (f i)) :
    x = (signedRealCoordinateBasis f (fun p ↦ decide (η (e p) < 0))).equivFun.symm t := by
  apply realCoordinateWeightMap_injective e
  rw [realCoordinateWeightMap_signed_expansion]
  exact hx

theorem coordinate_root_finset_of_ordered_image {ι I V : Type*} [Fintype ι]
    [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (E : Type*) (e : Basis I ℂ V) (η : V →+ ℝ)
    (root : ι → V) (positive : ι → Prop) (β : ι → I → ℝ)
    (hβ : ∀ α, realCoordinateWeightMap e (β α) = root α) {n : ℕ} (f : Fin n ≃ I)
    (hf : (Finset.univ.filter positive).image root = complexPositiveRowRoots E (nonnegativeHeightBasis e η) f) :
    let r := signedRealCoordinateBasis f (fun p ↦ decide (η (e p) < 0))
    positiveCoordinateRoots positive β =
      (if Nonempty E then orthogonalPositiveShortRoots r else ∅) ∪ orthogonalPositiveLongRoots r := by
  intro r
  let W := realCoordinateWeightMap e
  have hr := complexPositiveRowRoots_image_real_basis E r (nonnegativeHeightBasis e η) f W
    (realCoordinateWeightMap_signed_basis e η f)
  apply finset_eq_of_injective_image W (realCoordinateWeightMap_injective e)
  have hw : (positiveCoordinateRoots positive β).image W = (Finset.univ.filter positive).image root := by
    simp only [positiveCoordinateRoots, Finset.image_image]
    congr 1
    funext α
    exact hβ α
  exact hw.trans (hf.trans (by simpa only [r, Finset.image_union] using hr.symm))

theorem signature_parity_real_halfSum_shift {ε δ : ℕ} (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    (Fintype.card (Fin ε × Fin δ) : ℝ) +
      (if Nonempty (Fin ((ε + δ) % 2)) then (1 / 2 : ℝ) else 0) = ((ε + δ : ℕ) : ℝ) / 2 := by
  have he : ε = 0 ∨ ε = 1 := by omega
  have hd : δ = 0 ∨ δ = 1 := by omega
  have h0 : ¬ Nonempty (Fin 0) := fun ⟨i⟩ ↦ Fin.elim0 i
  have h1 : Nonempty (Fin 1) := ⟨0⟩
  rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num [h0, h1]

section Cartan
universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)
  {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Subsingleton J]

theorem bottomLayer_ordered_coordinate_roots_rho (E : Type*)
    (ef : Basis (I ⊕ J) ℂ (Module.Dual ℂ Q.C.h)) (ec : Basis I ℂ C.Weight)
    (β : Q.C.h.root → I → ℝ) (hβ : ∀ α, realCoordinateWeightMap ec (β α) = C.root α)
    (hp : ∀ i, C.includeCompact.dualMap (ef (.inl i)) = ec i)
    (hz : ∀ j, C.includeCompact.dualMap (ef (.inr j)) = 0)
    (hfull : Set.range (fun α : Q.C.h.root ↦ α.val.toLinear) = compactRowCoordinateRoots E ef)
    (hres : Set.range C.root = compactRowCoordinateRoots (E ⊕ J) ec)
    (hregular : ∀ α : Q.C.h.root, (α.val (C.includeCompact C.positiveElement)).re ≠ 0)
    (hpositive : ∀ α : Q.C.h.root, Q.C.rootBase.IsPos α ↔ 0 < (α.val (C.includeCompact C.positiveElement)).re)
    (hdisjoint : Nonempty E → ¬ Nonempty J) {n : ℕ} (hcard : Fintype.card I = n) :
    let η := cartanWeightRealEvaluation D.h C.positiveElement
    ∃ f : Fin n ≃ I,
      let r := signedRealCoordinateBasis f (fun p ↦ decide (η (ec p) < 0))
      positiveCoordinateRoots Q.C.rootBase.IsPos β =
        (if Nonempty (E ⊕ J) then orthogonalPositiveShortRoots r else ∅) ∪ orthogonalPositiveLongRoots r ∧
      coordinateRootHalfSum Q.C.rootBase.IsPos β =
        r.equivFun.symm (fun i ↦ (((n - (i.val + 1) : ℕ) : ℝ) +
          (Fintype.card J : ℝ) + if Nonempty E then 1 / 2 else 0)) := by
  subst n
  intro η
  obtain ⟨f, hn, hs, ha, hf⟩ := ordered_positive_root_image_of_regular (E ⊕ J) ec η C.root
    Q.C.rootBase.IsPos hres hregular hpositive
  refine ⟨f, ?_, ?_⟩
  · exact coordinate_root_finset_of_ordered_image (E ⊕ J) ec η C.root Q.C.rootBase.IsPos β hβ f hf
  · apply real_coordinate_eq_of_weight_expansion ec η f
    rw [bottomLayer_rho_all_coordinate_halfSum C _ β hβ]
    have hr := bottomLayer_rho_in_compact_order C E ef ec hp hz hfull hpositive hdisjoint f hn
      (fun ⟨z⟩ ↦ hs ⟨.inl z⟩) (fun ⟨z⟩ ↦ hs ⟨.inr z⟩) ha
    by_cases hE : Nonempty E <;> simpa [hE] using hr

end Cartan

section Signature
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

theorem signature_original_ordered_coordinate_roots_rho (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    let E := Fin ((ε + δ) % 2) ⊕ (Fin ε × Fin δ)
    let e := signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
    let η := cartanWeightRealEvaluation D.h C.positiveElement
    ∃ f : Fin (a + b) ≃ Fin a ⊕ Fin b,
      let r := signedRealCoordinateBasis f (fun p ↦ decide (η (e p) < 0))
      signaturePositiveRootCoordinates P hθ D Q C hD =
        (if Nonempty E then orthogonalPositiveShortRoots r else ∅) ∪ orthogonalPositiveLongRoots r ∧
      signatureRestrictedRhoCoordinates P hθ D Q C hD =
        r.equivFun.symm (fun i ↦ (((a + b - (i.val + 1) : ℕ) : ℝ) + ((ε + δ : ℕ) : ℝ) / 2)) := by
  have hh := bottomLayer_ordered_coordinate_roots_rho C (Fin ((ε + δ) % 2))
    (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
    (signatureRestrictedRootCoordinates P hθ D Q C hD)
    (signatureRestrictedRootCoordinates_weight P hθ D Q C hD hε hδ)
    (signature_full_dualBasis_restrict_plane (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signature_full_dualBasis_restrict_unpaired (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signature_original_full_root_range P hθ D Q C hD hε hδ)
    (signature_original_restricted_root_range P hθ D Q C hD hε hδ)
    (signature_bottomLayer_compact_positiveElement_regular (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signature_bottomLayer_full_positive_iff (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signature_full_short_extra_disjoint hε hδ) (n := a + b)
    (by simp only [Fintype.card_sum, Fintype.card_fin])
  simpa only [signaturePositiveRootCoordinates, signatureRestrictedRhoCoordinates,
    add_assoc, signature_parity_real_halfSum_shift hε hδ] using hh

end Signature
end ClassicalFPP.SectionSix

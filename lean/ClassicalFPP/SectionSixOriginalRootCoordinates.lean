import ClassicalFPP.SectionSixOriginalCoordinateMetric

/-! Real coordinates of the actual restricted full roots. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem orthogonal_root_additive_image_mem {E I V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (S : AddSubgroup W) (A : V →+ W) (e : I → V) (he : ∀ i, A (e i) ∈ S)
    {ν : V} (hν : ν ∈ compactRowCoordinateRoots E e) : A ν ∈ S := by
  rcases hν with ⟨_, (⟨_, i, rfl | rfl⟩ | ⟨i, j, _, rfl | rfl | rfl⟩)⟩
  · exact he i
  · rw [map_neg]
    exact S.neg_mem (he i)
  · rw [map_sub]
    exact S.sub_mem (he i) (he j)
  · rw [map_add]
    exact S.add_mem (he i) (he j)
  · rw [map_neg, map_add]
    exact S.neg_mem (S.add_mem (he i) (he j))

theorem realCoordinateWeightMap_re_coordinates_of_range {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (e : Basis I ℂ V) (μ : V) (hμ : ∃ t, realCoordinateWeightMap e t = μ) :
    realCoordinateWeightMap e (fun p ↦ (e.repr μ p).re) = μ := by
  obtain ⟨t, rfl⟩ := hμ
  simp only [realCoordinateWeightMap_coefficients, Complex.ofReal_re]

theorem restricted_coordinate_root_mem_real_range {E I J V W : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (ec : Basis I ℂ W) (ef : Basis (I ⊕ J) ℂ V) (A : V →ₗ[ℂ] W)
    (hp : ∀ p, A (ef (.inl p)) = ec p) (hz : ∀ z, A (ef (.inr z)) = 0)
    {ν : V} (hν : ν ∈ compactRowCoordinateRoots E ef) :
    ∃ t : I → ℝ, realCoordinateWeightMap ec t = A ν := by
  let S := LinearMap.range (realCoordinateWeightMap ec)
  have hb : ∀ j, A (ef j) ∈ S := by
    rintro (p | z)
    · rw [hp]
      exact ⟨Pi.single p 1, realCoordinateWeightMap_single ec p⟩
    · rw [hz]
      exact S.zero_mem
  exact orthogonal_root_additive_image_mem S.toAddSubgroup A.toAddMonoidHom ef hb hν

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

theorem signature_root_mem_real_coordinate_range (hε : ε ≤ 1) (hδ : δ ≤ 1) (α : Q.C.h.root) :
    ∃ t : Fin a ⊕ Fin b → ℝ,
      realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) t =
        C.root α := by
  apply restricted_coordinate_root_mem_real_range
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
    (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    C.includeCompact.dualMap
    (signature_full_dualBasis_restrict_plane (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signature_full_dualBasis_restrict_unpaired (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (E := Fin ((ε + δ) % 2)) (ν := α.val.toLinear)
  change α.val.toLinear ∈ compactRowCoordinateRoots (Fin ((ε + δ) % 2))
    (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
  have hr : α.val.toLinear ∈ compactRowCoordinateRoots (Fin ((ε + δ) % 2))
      (signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD) := by
    rw [← signature_original_full_root_range P hθ D Q C hD hε hδ]
    exact Set.mem_range_self α
  exact hr

def signatureRestrictedRootCoordinates (α : Q.C.h.root) : Fin a ⊕ Fin b → ℝ :=
  fun p ↦ ((signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr (C.root α) p).re

theorem signatureRestrictedRootCoordinates_weight (hε : ε ≤ 1) (hδ : δ ≤ 1) (α : Q.C.h.root) :
    realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
      (signatureRestrictedRootCoordinates P hθ D Q C hD α) = C.root α :=
  realCoordinateWeightMap_re_coordinates_of_range
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) (C.root α)
    (signature_root_mem_real_coordinate_range P hθ D Q C hD hε hδ α)

include hθ hD in
theorem signature_restricted_root_isRealWeight (hε : ε ≤ 1) (hδ : δ ≤ 1) (α : Q.C.h.root) :
    C.IsRealWeight (C.root α) :=
  (signature_isRealWeight_iff_exists_real_coordinates (Fin ε) (Fin a) (Fin δ) (Fin b)
    P hθ D Q C hD (C.root α)).mpr (signature_root_mem_real_coordinate_range P hθ D Q C hD hε hδ α)

theorem signatureRestrictedRootCoordinates_ne_zero (hε : ε ≤ 1) (hδ : δ ≤ 1) (α : Q.C.h.root) :
    signatureRestrictedRootCoordinates P hθ D Q C hD α ≠ 0 := by
  intro hz
  let W := realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
  have he := signatureRestrictedRootCoordinates_weight P hθ D Q C hD hε hδ α
  exact signature_bottomLayer_root_nonzero (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD α
    (he.symm.trans ((congrArg W hz).trans (map_zero W)))

end ClassicalFPP.SectionSix

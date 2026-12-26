import ClassicalFPP.SectionSixOriginalRootCoordinates

/-! Exact comparison of the original chamber projection with its real coordinates. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

def positiveCoordinateRoots {ι X : Type*} [Fintype ι] [DecidableEq X]
    (positive : ι → Prop) (β : ι → X) : Finset X :=
  (Finset.univ.filter positive).image β

def coordinateRootHalfSum {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]
    (positive : ι → Prop) (β : ι → X) : X :=
  (1 / 2 : ℝ) • ∑ α ∈ Finset.univ.filter positive, β α

section Transfer
universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)
  {X : Type*} [AddCommGroup X] [Module ℝ X] [DecidableEq X]
  (W : X →ₗ[ℝ] C.Weight) (β : Q.C.h.root → X)
  (hW : ∀ x, C.IsRealWeight (W x)) (hβ : ∀ α, W (β α) = C.root α)

include hW hβ in
theorem bottomLayer_dominant_iff_coordinate_roots (x : X) :
    C.Dominant (fun _ ↦ True) (W x) ↔
      ∀ γ ∈ positiveCoordinateRoots Q.C.rootBase.IsPos β,
        0 ≤ (D.weightForm.compl₁₂ W W) x γ := by
  constructor
  · rintro ⟨_, hd⟩ γ hγ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hγ
    have hp := (Finset.mem_filter.mp hα).2
    change 0 ≤ D.weightForm (W x) (W (β α))
    rw [hβ]
    exact hd α trivial hp
  · intro hd
    refine ⟨hW x, ?_⟩
    intro α _ hp
    have hmem : β α ∈ positiveCoordinateRoots Q.C.rootBase.IsPos β :=
      Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
    have hv := hd (β α) hmem
    change 0 ≤ D.weightForm (W x) (W (β α)) at hv
    rw [hβ] at hv
    exact hv

include hW hβ in
theorem bottomLayer_projection_iff_coordinate_projection
    (hsurj : ∀ μ : C.Weight, C.IsRealWeight μ → ∃ x, W x = μ) (ν target : X) :
    C.IsProjection (fun _ ↦ True) (W ν) (W target) ↔
      IsBilinearRootProjection (D.weightForm.compl₁₂ W W)
        (positiveCoordinateRoots Q.C.rootBase.IsPos β) ν target := by
  have hdom := bottomLayer_dominant_iff_coordinate_roots C W β hW hβ
  constructor
  · rintro ⟨hd, hm⟩
    refine ⟨(hdom target).mp hd, ?_⟩
    intro η hη
    have hv := hm (W η) ((hdom η).mpr hη)
    change D.weightForm (W (ν - target)) (W (ν - target)) ≤
      D.weightForm (W (ν - η)) (W (ν - η))
    simpa only [map_sub] using hv
  · rintro ⟨hd, hm⟩
    refine ⟨(hdom target).mpr hd, ?_⟩
    intro μ hμ
    obtain ⟨η, rfl⟩ := hsurj μ hμ.1
    have hv := hm η ((hdom η).mp hμ)
    change D.weightForm (W (ν - target)) (W (ν - target)) ≤
      D.weightForm (W (ν - η)) (W (ν - η)) at hv
    simpa only [map_sub] using hv

include hβ in
theorem bottomLayer_rho_all_coordinate_halfSum :
    W (coordinateRootHalfSum Q.C.rootBase.IsPos β) = C.rho (fun _ ↦ True) := by
  rw [coordinateRootHalfSum, map_smul, map_sum]
  simp only [hβ]
  ext T
  simp only [BottomLayerCartan.rho, true_and, LinearMap.smul_apply, Complex.real_smul, smul_eq_mul]
  norm_num

include hW hβ in
theorem bottomLayer_isLambdaA_of_coordinate_projection
    (hsurj : ∀ μ : C.Weight, C.IsRealWeight μ → ∃ x, W x = μ)
    (μ : C.Weight) (v target : X) (hshift : μ + (2 : ℂ) • D.rho = W v)
    (hdom : C.Dominant (fun _ ↦ True) (μ + (2 : ℂ) • D.rho))
    (hproj : IsBilinearRootProjection (D.weightForm.compl₁₂ W W)
      (positiveCoordinateRoots Q.C.rootBase.IsPos β)
      (v - coordinateRootHalfSum Q.C.rootBase.IsPos β) target) :
    C.IsLambdaA μ (W target) := by
  refine ⟨by simpa only [two_smul] using hdom, ?_⟩
  have hp := (bottomLayer_projection_iff_coordinate_projection C W β hW hβ hsurj
    (v - coordinateRootHalfSum Q.C.rootBase.IsPos β) target).mpr hproj
  have hv : W (v - coordinateRootHalfSum Q.C.rootBase.IsPos β) =
      μ + (2 : ℂ) • D.rho - C.rho (fun _ ↦ True) := by
    rw [map_sub, ← hshift, bottomLayer_rho_all_coordinate_halfSum C W β hβ]
  rw [hv] at hp
  simpa only [two_smul] using hp

end Transfer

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

def signaturePositiveRootCoordinates : Finset (Fin a ⊕ Fin b → ℝ) :=
  positiveCoordinateRoots Q.C.rootBase.IsPos (signatureRestrictedRootCoordinates P hθ D Q C hD)

def signatureRestrictedRhoCoordinates : Fin a ⊕ Fin b → ℝ :=
  coordinateRootHalfSum Q.C.rootBase.IsPos (signatureRestrictedRootCoordinates P hθ D Q C hD)

theorem signature_dominant_iff_coordinate_roots (hε : ε ≤ 1) (hδ : δ ≤ 1) (x : Fin a ⊕ Fin b → ℝ) :
    C.Dominant (fun _ ↦ True)
      (realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) x) ↔
      ∀ γ ∈ signaturePositiveRootCoordinates P hθ D Q C hD,
        0 ≤ signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD x γ :=
  bottomLayer_dominant_iff_coordinate_roots C _ _
    (signature_isRealWeight_realCoordinateWeightMap (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signatureRestrictedRootCoordinates_weight P hθ D Q C hD hε hδ) x

theorem signature_projection_iff_coordinate_projection (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (ν target : Fin a ⊕ Fin b → ℝ) :
    C.IsProjection (fun _ ↦ True)
      (realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) ν)
      (realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) target) ↔
      IsBilinearRootProjection (signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD)
        (signaturePositiveRootCoordinates P hθ D Q C hD) ν target :=
  bottomLayer_projection_iff_coordinate_projection C _ _
    (signature_isRealWeight_realCoordinateWeightMap (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signatureRestrictedRootCoordinates_weight P hθ D Q C hD hε hδ)
    (fun μ hμ ↦ (signature_isRealWeight_iff_exists_real_coordinates (Fin ε) (Fin a) (Fin δ) (Fin b)
      P hθ D Q C hD μ).mp hμ) ν target

theorem signatureRestrictedRhoCoordinates_weight (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
      (signatureRestrictedRhoCoordinates P hθ D Q C hD) = C.rho (fun _ ↦ True) :=
  bottomLayer_rho_all_coordinate_halfSum C _ _ (signatureRestrictedRootCoordinates_weight P hθ D Q C hD hε hδ)

theorem signature_isLambdaA_of_coordinate_projection (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (μ : C.Weight) (v target : Fin a ⊕ Fin b → ℝ)
    (hshift : μ + (2 : ℂ) • D.rho =
      realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) v)
    (hdom : C.Dominant (fun _ ↦ True) (μ + (2 : ℂ) • D.rho))
    (hproj : IsBilinearRootProjection (signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD)
      (signaturePositiveRootCoordinates P hθ D Q C hD)
      (v - signatureRestrictedRhoCoordinates P hθ D Q C hD) target) :
    C.IsLambdaA μ
      (realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) target) :=
  bottomLayer_isLambdaA_of_coordinate_projection C _ _
    (signature_isRealWeight_realCoordinateWeightMap (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signatureRestrictedRootCoordinates_weight P hθ D Q C hD hε hδ)
    (fun η hη ↦ (signature_isRealWeight_iff_exists_real_coordinates (Fin ε) (Fin a) (Fin δ) (Fin b)
      P hθ D Q C hD η).mp hη) μ v target hshift hdom hproj

end Signature
end ClassicalFPP.SectionSix

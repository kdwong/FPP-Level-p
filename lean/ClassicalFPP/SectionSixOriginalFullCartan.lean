import ClassicalFPP.SectionSixCompactCentralizerAbelian

/-! The original full Cartan and its compact projection in paired coordinates. -/

noncomputable section
open Matrix LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)

def signatureAmbientCompactDiagonal (t : I ⊕ K → ℂ) : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K :=
  ((signatureCompactDiagonalMap P hθ t : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)

theorem signatureAmbientCompactDiagonal_image (t : I ⊕ K → ℂ) :
    signaturePairedComplexificationEquiv E I F K (signatureAmbientCompactDiagonal E I F K P hθ t) =
      signaturePairedDiagonal E I F K t :=
  signatureCompactDiagonal_image P hθ t

def signatureAmbientCompactCentralizer : LieSubalgebra ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) :=
  lieFamilyCentralizer (signatureAmbientCompactDiagonal E I F K P hθ)

theorem signatureAmbientCompactCentralizer_map_iff (X : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) :
    X ∈ signatureAmbientCompactCentralizer E I F K P hθ ↔
      signaturePairedComplexificationEquiv E I F K X ∈ signaturePairedCompactCentralizer E I F K := by
  let f := signaturePairedComplexificationEquiv E I F K
  have hmap (t : I ⊕ K → ℂ) : f (signatureAmbientCompactDiagonal E I F K P hθ t) =
      signaturePairedDiagonal E I F K t := signatureAmbientCompactDiagonal_image E I F K P hθ t
  change (∀ t, ⁅signatureAmbientCompactDiagonal E I F K P hθ t, X⁆ = 0) ↔
    ∀ t, ⁅signaturePairedDiagonal E I F K t, f X⁆ = 0
  constructor
  · intro hX t
    have he := congrArg f (hX t)
    rw [f.map_lie, hmap, map_zero] at he
    exact he
  · intro hX t
    apply f.injective
    change f ⁅signatureAmbientCompactDiagonal E I F K P hθ t, X⁆ = f 0
    rw [f.map_lie, hmap, map_zero]
    exact hX t

theorem signatureAmbientCompactCentralizer_isLieAbelian [Subsingleton E] [Subsingleton F] :
    IsLieAbelian (signatureAmbientCompactCentralizer E I F K P hθ) := by
  letI : IsLieAbelian (lieFamilyCentralizer (signaturePairedDiagonal E I F K)) := by
    exact signaturePairedCompactCentralizer_isLieAbelian E I F K
  exact lieFamilyCentralizer_isLieAbelian_of_map (signaturePairedComplexificationEquiv E I F K).toLieHom
    (signaturePairedComplexificationEquiv E I F K).injective
    (signatureAmbientCompactDiagonal E I F K P hθ) (signaturePairedDiagonal E I F K)
    (signatureAmbientCompactDiagonal_image E I F K P hθ)

variable [Subsingleton E] [Subsingleton F]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

include C hD in
theorem signature_bottomLayer_fullCartan_eq :
    Q.C.h = signatureAmbientCompactCentralizer E I F K P hθ := by
  apply cartan_eq_familyCentralizer Q.C.h (signatureAmbientCompactDiagonal E I F K P hθ) ?_
    (signatureAmbientCompactCentralizer_isLieAbelian E I F K P hθ)
  intro t
  let T : D.h := ⟨signatureCompactDiagonalMap P hθ t, by
    rw [hD]
    exact signatureCompactDiagonal_mem_standardCartan E I F K P hθ t⟩
  have he := C.include_eq T
  change (C.includeCompact T : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
    signatureAmbientCompactDiagonal E I F K P hθ t at he
  rw [← he]
  exact (C.includeCompact T).property

include C hD hθ in
theorem signature_bottomLayer_fullCartan_image (T : Q.C.h) :
    signaturePairedComplexificationEquiv E I F K T.val ∈ signaturePairedCompactCentralizer E I F K := by
  apply (signatureAmbientCompactCentralizer_map_iff E I F K P hθ T.val).mp
  rw [← signature_bottomLayer_fullCartan_eq E I F K P hθ D Q C hD]
  exact T.property

include hθ hD in
theorem signature_bottomLayer_project_matrix (T : Q.C.h) :
    (signatureCompactLieHom E I F K P (C.projectCompact T)).val =
      Matrix.diagonal (signaturePairedComplexificationEquiv E I F K T.val).val.diag := by
  let f := signaturePairedComplexificationEquiv E I F K
  have ht : (f (P.theta.toLinearMap.baseChange ℂ T.val)).val =
      matrixTheta (orthogonalRowColor E I F K) (f T.val).val := by
    change (signaturePairedComplexificationEquiv E I F K (complexificationLieEquiv P.theta T.val)).val = _
    rw [hθ]
    exact signaturePairedComplexificationEquiv_theta E I F K T.val
  change (f ((C.projectCompact T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)).val = _
  rw [C.project_eq, map_smul, map_add]
  change (1 / 2 : ℂ) • ((f T.val).val + (f (P.theta.toLinearMap.baseChange ℂ T.val)).val) = _
  rw [ht]
  exact signaturePairedCompactCentralizer_theta_average E I F K (f T.val)
    (signature_bottomLayer_fullCartan_image E I F K P hθ D Q C hD T)

include hθ hD in
theorem signature_bottomLayer_project_plane_coordinates (T : Q.C.h) :
    signatureChosenCompactCartanEquiv E I F K P D hθ hD (C.projectCompact T) =
      signaturePlaneCoordinates E I F K (signaturePairedComplexificationEquiv E I F K T.val).val := by
  change signaturePlaneCoordinates E I F K (signatureCompactLieHom E I F K P (C.projectCompact T)).val = _
  rw [signature_bottomLayer_project_matrix E I F K P hθ D Q C hD T]
  ext p
  change Matrix.diagonal (signaturePairedComplexificationEquiv E I F K T.val).val.diag
    (signaturePlaneIndex p) (signaturePlaneIndex p) = _
  rw [Matrix.diagonal_apply_eq]
  rfl

end ClassicalFPP.SectionSix

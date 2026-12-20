import ClassicalFPP.SectionSixFullCartanMatrixCoordinates

/-! Coordinates of the original full Cartan and the zero extension of compact weights. -/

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

include C hD hθ in
theorem signature_bottomLayer_fullCartan_map :
    Q.C.h.map (signaturePairedComplexificationEquiv E I F K).toLieHom =
      signaturePairedCompactCentralizer E I F K := by
  let f := signaturePairedComplexificationEquiv E I F K
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact signature_bottomLayer_fullCartan_image E I F K P hθ D Q C hD ⟨X, hX⟩
  · intro hY
    refine ⟨f.symm Y, ?_, f.apply_symm_apply Y⟩
    rw [signature_bottomLayer_fullCartan_eq E I F K P hθ D Q C hD]
    apply (signatureAmbientCompactCentralizer_map_iff E I F K P hθ (f.symm Y)).mpr
    change f (f.symm Y) ∈ signaturePairedCompactCentralizer E I F K
    rw [f.apply_symm_apply]
    exact hY

def signatureOriginalFullCartanLieEquiv : Q.C.h ≃ₗ⁅ℂ⁆ signaturePairedCompactCentralizer E I F K :=
  (signaturePairedComplexificationEquiv E I F K).ofSubalgebras Q.C.h
    (signaturePairedCompactCentralizer E I F K) (signature_bottomLayer_fullCartan_map E I F K P hθ D Q C hD)

theorem signatureOriginalFullCartanLieEquiv_apply (T : Q.C.h) :
    (signatureOriginalFullCartanLieEquiv E I F K P hθ D Q C hD T).val =
      signaturePairedComplexificationEquiv E I F K T.val := rfl

def signatureOriginalFullCartanCoordinateEquiv :
    Q.C.h ≃ₗ[ℂ] ((I ⊕ K → ℂ) × (E × F → ℂ)) :=
  (signatureOriginalFullCartanLieEquiv E I F K P hθ D Q C hD).toLinearEquiv.trans
    (signaturePairedFullCoordinateEquiv E I F K)

theorem signatureOriginalFullCartanCoordinateEquiv_apply (T : Q.C.h) :
    signatureOriginalFullCartanCoordinateEquiv E I F K P hθ D Q C hD T =
      (signaturePlaneCoordinates E I F K (signaturePairedComplexificationEquiv E I F K T.val).val,
       signatureUnpairedCoordinates E I F K (signaturePairedComplexificationEquiv E I F K T.val).val) := rfl

theorem signatureOriginalFullCartanCoordinateEquiv_first (T : Q.C.h) :
    (signatureOriginalFullCartanCoordinateEquiv E I F K P hθ D Q C hD T).1 =
      signatureChosenCompactCartanEquiv E I F K P D hθ hD (C.projectCompact T) :=
  (signature_bottomLayer_project_plane_coordinates E I F K P hθ D Q C hD T).symm

theorem signatureOriginalFullCartanCoordinateEquiv_include (S : D.h) :
    signatureOriginalFullCartanCoordinateEquiv E I F K P hθ D Q C hD (C.includeCompact S) =
      (signatureChosenCompactCartanEquiv E I F K P D hθ hD S, 0) := by
  rw [signatureOriginalFullCartanCoordinateEquiv_apply]
  apply Prod.ext
  · change signaturePlaneCoordinates E I F K
      (signaturePairedComplexificationEquiv E I F K (C.includeCompact S : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)).val = _
    rw [C.include_eq]
    rfl
  · change signatureUnpairedCoordinates E I F K
      (signaturePairedComplexificationEquiv E I F K (C.includeCompact S : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)).val = 0
    rw [C.include_eq]
    change signatureUnpairedCoordinates E I F K (signatureCompactLieHom E I F K P S.val).val = 0
    rw [signatureChosenCompactWeight_diagonal E I F K P D hθ hD S]
    ext p
    exact Matrix.diagonal_apply_ne _ (by simp)

theorem signatureOriginalFullCartanCoordinateEquiv_project (t : I ⊕ K → ℂ) (u : E × F → ℂ) :
    C.projectCompact ((signatureOriginalFullCartanCoordinateEquiv E I F K P hθ D Q C hD).symm (t, u)) =
      (signatureChosenCompactCartanEquiv E I F K P D hθ hD).symm t := by
  apply (signatureChosenCompactCartanEquiv E I F K P D hθ hD).injective
  rw [← signatureOriginalFullCartanCoordinateEquiv_first E I F K P hθ D Q C hD,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem signature_compact_weight_extension_full_coordinates (μ : Module.Dual ℂ D.h)
    (t : I ⊕ K → ℂ) (u : E × F → ℂ) :
    (μ.comp C.projectCompact)
      ((signatureOriginalFullCartanCoordinateEquiv E I F K P hθ D Q C hD).symm (t, u)) =
      μ ((signatureChosenCompactCartanEquiv E I F K P D hθ hD).symm t) := by
  change μ (C.projectCompact ((signatureOriginalFullCartanCoordinateEquiv E I F K P hθ D Q C hD).symm (t, u))) = _
  rw [signatureOriginalFullCartanCoordinateEquiv_project]

end ClassicalFPP.SectionSix

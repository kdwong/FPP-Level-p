import ClassicalFPP.CartanEigenspaces
import ClassicalFPP.SectionSixSignatureMatrices
import ClassicalFPP.CompactBottomCartan
import ClassicalFPP.PairedMatrixRoots

/-! The original compact algebra in paired orthogonal matrix coordinates. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))

def signatureCompactLieHom : P.k →ₗ⁅ℂ⁆
    skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)) :=
  (signaturePairedComplexificationEquiv E I F K).toLieHom.comp P.k.incl

theorem signatureCompactLieHom_injective :
    Function.Injective (signatureCompactLieHom E I F K P) := by
  intro x y h
  exact Subtype.ext ((signaturePairedComplexificationEquiv E I F K).injective h)

theorem signatureCompactLieHom_theta
    (hθ : P.theta = signatureRealCartan E I F K) (X : P.k) :
    matrixTheta (orthogonalRowColor E I F K) (signatureCompactLieHom E I F K P X).val =
      (signatureCompactLieHom E I F K P X).val := by
  have hX := (cartan_compact_iff_complexTheta_fixed P X.val).mp X.property
  rw [hθ] at hX
  change matrixTheta (orthogonalRowColor E I F K)
    (signaturePairedComplexificationEquiv E I F K X.val).val =
      (signaturePairedComplexificationEquiv E I F K X.val).val
  rw [← signaturePairedComplexificationEquiv_theta]
  exact congrArg (fun z ↦ (signaturePairedComplexificationEquiv E I F K z).val) hX

theorem signatureCompactLieHom_image_iff
    (hθ : P.theta = signatureRealCartan E I F K)
    (Y : skewAdjointMatricesLieSubalgebra
      (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K))) :
    (∃ X : P.k, signatureCompactLieHom E I F K P X = Y) ↔
      matrixTheta (orthogonalRowColor E I F K) Y.val = Y.val := by
  constructor
  · rintro ⟨X, rfl⟩
    exact signatureCompactLieHom_theta E I F K P hθ X
  · intro hY
    let f := signaturePairedComplexificationEquiv E I F K
    have hx : f.symm Y ∈ P.k := by
      rw [cartan_compact_iff_complexTheta_fixed, hθ]
      apply f.injective
      apply Subtype.ext
      change (signaturePairedComplexificationEquiv E I F K
        (complexificationLieEquiv (signatureRealCartan E I F K) (f.symm Y))).val =
          (signaturePairedComplexificationEquiv E I F K (f.symm Y)).val
      rw [signaturePairedComplexificationEquiv_theta]
      change matrixTheta (orthogonalRowColor E I F K) (f (f.symm Y)).val = (f (f.symm Y)).val
      rw [f.apply_symm_apply]
      exact hY
    exact ⟨⟨f.symm Y, hx⟩, f.apply_symm_apply Y⟩

theorem signatureCompact_rootVector_lift
    (hθ : P.theta = signatureRealCartan E I F K)
    (i j : OrthogonalCompactIndex E I F K)
    (hij : orthogonalRowColor E I F K i = orthogonalRowColor E I F K j) :
    ∃ X : P.k, signatureCompactLieHom E I F K P X =
      orthogonalPairingRootVector (orthogonalCompactOpposite E I F K)
        (orthogonalCompactOpposite_involutive E I F K) i j := by
  apply (signatureCompactLieHom_image_iff E I F K P hθ _).mpr
  exact orthogonalPairingRootVector_theta _ _ _ (orthogonalRowColor_opposite E I F K) i j hij

end ClassicalFPP.SectionSix

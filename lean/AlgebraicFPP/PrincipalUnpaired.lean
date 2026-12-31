import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixOriginalFullRoots

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option Elab.async false
set_option quotPrecheck false
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 655000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

private theorem basis_extra {J B H : Type} [Fintype J] [Fintype B]
    [DecidableEq J] [DecidableEq B] [AddCommGroup H] [Module ℂ H]
    (q : H ≃ₗ[ℂ] ((J → ℂ) × (B → ℂ))) (u : B) :
    q (Basis.ofEquivFun ((q.trans
      ((LinearEquiv.refl ℂ (J → ℂ)).prodCongr (imaginaryScalarEquiv (B → ℂ)))).trans
      (LinearEquiv.sumArrowLequivProdArrow J B ℂ ℂ).symm) (.inr u)) =
      (0,(-Complex.I) • (Pi.single u (1 : ℂ))) := by
  let D := (LinearEquiv.refl ℂ (J → ℂ)).prodCongr (imaginaryScalarEquiv (B → ℂ))
  simp only [Basis.coe_ofEquivFun]
  change q (q.symm (D.symm
    (LinearEquiv.sumArrowLequivProdArrow J B ℂ ℂ (Pi.single (.inr u) 1)))) = _
  rw [q.apply_symm_apply,sumArrow_single_right]
  rfl

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  [Subsingleton E] [Subsingleton F]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)


local notation "φ" => signaturePairedComplexificationEquiv E I F K
local notation "v₀" => signatureOriginalFullCartanBasis E I F K P hθ D Q C hD
local notation "q₀" => signatureOriginalFullCartanCoordinateEquiv E I F K P hθ D Q C hD

/-- The unpaired coordinate in the full Cartan. Its normalization is the
inverse of multiplication by the imaginary unit. -/
theorem signature_axis_unpaired (u : E × F) :
    ((φ) ((v₀) (.inr u)).val).val =
      signatureUnpairedCrossMatrix ((-Complex.I) • (Pi.single u (1 : ℂ))) := by
  let T := (v₀) (.inr u)
  have hc : (q₀) T = (0,(-Complex.I) • (Pi.single u (1 : ℂ))) :=
    basis_extra (q₀) u
  have h := signaturePairedCompactCentralizer_reconstruct E I F K ((φ) T.val)
    (signature_bottomLayer_fullCartan_image E I F K P hθ D Q C hD T)
  change ((φ) T.val).val = _
  rw [signatureOriginalFullCartanCoordinateEquiv_apply] at hc
  have hz := Prod.mk.inj hc
  rw [hz.1,hz.2] at h
  have he : @signatureCartanDiagonalCoordinate E I F K (0 : I ⊕ K → ℂ) = 0 := by
    funext i
    rcases i with (i|i|i)|(i|i|i) <;> simp [signatureCartanDiagonalCoordinate,signatureCartanWeight,compactRowCartanWeight]
  rw [h,he]
  apply Matrix.ext
  intro i j
  simp

#print axioms signature_axis_unpaired
end ClassicalFPP.SectionSix

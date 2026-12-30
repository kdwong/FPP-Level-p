import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixRealCompactCartan
import ClassicalFPP.SectionSixStandardCompactCoordinates

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

/-- Coordinates which are imaginary on every real coordinate vector
parametrize a conjugation-stable complex subspace. -/
theorem imaginary_coordinate_stability {I W g : Type}
    [AddCommGroup W] [Module ℂ W] [LieRing g] [LieAlgebra ℝ g]
    (q : W ≃ₗ[ℂ] (I → ℂ)) (j : W →ₗ[ℂ] (ℂ ⊗[ℝ] g))
    (r : (I → ℝ) → g)
    (hr : ∀ t : I → ℝ, j (q.symm (fun p ↦ (t p : ℂ))) = Complex.I ⊗ₜ[ℝ] r t)
    (x : W) :
    ∃ y : W, j y = complexificationConjugation g (j x) := by
  let u : I → ℝ := fun i ↦ (q x i).re
  let v : I → ℝ := fun i ↦ (q x i).im
  let z (t : I → ℝ) := q.symm (fun p ↦ (t p : ℂ))
  have h (t : I → ℝ) : complexificationConjugation g (j (z t)) = -j (z t) := by
    unfold z
    rw [hr,complexificationConjugation_tmul,Complex.conj_I,TensorProduct.neg_tmul]
  have hx : x = z u + Complex.I • z v := by
    apply q.injective
    rw [map_add,map_smul]
    unfold z
    rw [q.apply_symm_apply,q.apply_symm_apply]
    funext i
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,u,v,mul_comm]
      using (Complex.re_add_im (q x i)).symm
  refine ⟨-z u + Complex.I • z v, ?_⟩
  rw [show j x = j (z u) + Complex.I • j (z v) from
    (congrArg j hx).trans (by rw [map_add,map_smul])]
  rw [map_add,map_neg,map_smul,map_add,complexificationConjugation_smul,h,h,
    Complex.conj_I,neg_smul,smul_neg,neg_neg]

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)

theorem signature_standard_rotation (t : I ⊕ K → ℝ) :
    ((signatureStandardCompactCartanEquiv E I F K P hθ).symm
      (fun p ↦ (t p : ℂ))).val.val =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K (fun i ↦ t (.inl i)) (fun k ↦ t (.inr k)) := by
  apply (signaturePairedComplexificationEquiv E I F K).injective
  apply Subtype.ext
  change (signatureCompactLieHom E I F K P
    (((signatureStandardCompactCartanEquiv E I F K P hθ).symm (fun p ↦ (t p : ℂ))).val)).val = _
  rw [signatureStandardCompactCartanEquiv_matrix E I F K P hθ,
    LinearEquiv.apply_symm_apply]
  change Matrix.diagonal (signatureCartanDiagonalCoordinate (fun p ↦ (t p : ℂ))) =
    (signaturePairedComplexificationEquiv E I F K
      (Complex.I ⊗ₜ[ℝ] signatureRotation E I F K (fun i ↦ t (.inl i)) (fun k ↦ t (.inr k)))).val
  rw [signaturePairedComplexificationEquiv_grading]
  congr 1
  funext p
  rcases p with (e | i | i) | (f | k | k) <;>
    simp [signatureCartanDiagonalCoordinate, signatureCartanWeight, compactRowCartanWeight,
      signatureCompactWeight, compactRowWeight]

include hθ in
theorem signature_standard_stable (T : signatureStandardCompactCartan E I F K P) :
    ∃ S : signatureStandardCompactCartan E I F K P, S.val.val =
      complexificationConjugation (SignatureRealLieAlgebra E I F K) T.val.val :=
  imaginary_coordinate_stability (signatureStandardCompactCartanEquiv E I F K P hθ)
    (P.k.incl.toLinearMap.comp (signatureStandardCompactCartan E I F K P).incl.toLinearMap)
    (fun t ↦ signatureRotation E I F K (fun i ↦ t (.inl i)) (fun k ↦ t (.inr k)))
    (signature_standard_rotation E I F K P hθ) T

end ClassicalFPP.SectionSix

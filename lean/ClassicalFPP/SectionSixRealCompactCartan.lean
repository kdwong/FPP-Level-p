import ClassicalFPP.SectionSixOriginalFullRho
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces

/-! Real plane coordinates on the original compact Cartan. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

section Coordinates
variable {I H g : Type*} [AddCommGroup H] [Module ℂ H]
  [AddCommGroup g] [Module ℝ g]
  (q : H ≃ₗ[ℂ] (I → ℂ)) (j : H →ₗ[ℂ] (ℂ ⊗[ℝ] g)) (r : (I → ℝ) → g)
  (hr : ∀ t : I → ℝ, j (q.symm (fun p ↦ (t p : ℂ))) = Complex.I ⊗ₜ[ℝ] r t)

include hr in
theorem complexCartan_coordinate_decomposition (u : I → ℂ) :
    j (q.symm u) = Complex.I ⊗ₜ[ℝ] r (fun p ↦ (u p).re) -
      (1 : ℂ) ⊗ₜ[ℝ] r (fun p ↦ (u p).im) := by
  have hu : u = (fun p ↦ ((u p).re : ℂ)) + Complex.I • (fun p ↦ ((u p).im : ℂ)) := by
    funext p
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using (Complex.re_add_im (u p)).symm
  have ht (Y : g) : Complex.I • (Complex.I ⊗ₜ[ℝ] Y) = -((1 : ℂ) ⊗ₜ[ℝ] Y) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, Complex.I_mul_I, TensorProduct.neg_tmul]
  calc
    j (q.symm u) = j (q.symm ((fun p ↦ ((u p).re : ℂ)) +
      Complex.I • (fun p ↦ ((u p).im : ℂ)))) := congrArg (fun v ↦ j (q.symm v)) hu
    _ = _ := by rw [map_add, map_smul, map_add, map_smul, hr, hr, ht, sub_eq_add_neg]

include hr in
theorem complexCartan_coordinates_real_of_pure_imaginary
    (hzero : ∀ t : I → ℝ, r t = 0 → t = 0) (T : H) (Y : g)
    (hT : j T = Complex.I ⊗ₜ[ℝ] Y) : ∀ p, (q T p).im = 0 := by
  have he := complexCartan_coordinate_decomposition q j r hr (q T)
  rw [LinearEquiv.symm_apply_apply, hT] at he
  have hp := congrArg (complexificationPart Complex.reLm) he
  simp only [map_sub, complexificationPart_tmul, Complex.reLm_coe,
    Complex.I_re, zero_smul, Complex.one_re, one_smul, zero_sub] at hp
  have hz := hzero (fun p ↦ (q T p).im) (neg_eq_zero.mp hp.symm)
  intro p
  exact congrFun hz p

end Coordinates

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

theorem signatureRotation_coordinates_zero (t : I ⊕ K → ℝ)
    (h : signatureRotation E I F K (fun i ↦ t (.inl i)) (fun k ↦ t (.inr k)) = 0) : t = 0 := by
  funext p
  rcases p with i | k
  · have he := congrArg (fun X : SignatureRealLieAlgebra E I F K ↦
      X.val (.inl (.inr (.inl i))) (.inl (.inr (.inr i)))) h
    simpa [signatureRotation, signatureRotationMatrix, compactRowRotation, compactPairRotation,
      Matrix.fromBlocks, Matrix.diagonal_apply] using he
  · have he := congrArg (fun X : SignatureRealLieAlgebra E I F K ↦
      X.val (.inr (.inr (.inl k))) (.inr (.inr (.inr k)))) h
    simpa [signatureRotation, signatureRotationMatrix, compactRowRotation, compactPairRotation,
      Matrix.fromBlocks, Matrix.diagonal_apply] using he

variable {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

def signatureCompactCartanAmbient : D.h →ₗ[ℂ] (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) :=
  P.k.incl.toLinearMap.comp D.h.incl.toLinearMap

include hθ in
theorem signatureRotation_mem_kReal (t : I ⊕ K → ℝ) :
    signatureRotation E I F K (fun i ↦ t (.inl i)) (fun k ↦ t (.inr k)) ∈ P.kReal := by
  apply (mem_fixedLieSubalgebra P.theta _).mpr
  rw [hθ]
  apply Subtype.ext
  rw [signatureRealCartan_eq_neg_transpose]
  change -(signatureRotationMatrix E I F K _ _).transpose = signatureRotationMatrix E I F K _ _
  simp [signatureRotationMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    compactRowRotation_transpose]

theorem signatureChosenCompactCartanEquiv_matrix (T : D.h) :
    (signatureCompactLieHom E I F K P T.val).val =
      Matrix.diagonal (signatureCartanDiagonalCoordinate
        (signatureChosenCompactCartanEquiv E I F K P D hθ hD T)) := by
  have he := signatureChosenCompactWeight_diagonal E I F K P D hθ hD T
  rw [he]
  congr 1
  funext p
  rcases p with (e | i | i) | (f | k | k) <;> rfl

theorem signature_compact_real_coordinates_ambient (t : I ⊕ K → ℝ) :
    signatureCompactCartanAmbient E I F K P D
      ((signatureChosenCompactCartanEquiv E I F K P D hθ hD).symm (fun p ↦ (t p : ℂ))) =
        Complex.I ⊗ₜ[ℝ] signatureRotation E I F K (fun i ↦ t (.inl i)) (fun k ↦ t (.inr k)) := by
  apply (signaturePairedComplexificationEquiv E I F K).injective
  apply Subtype.ext
  change (signatureCompactLieHom E I F K P
    (((signatureChosenCompactCartanEquiv E I F K P D hθ hD).symm (fun p ↦ (t p : ℂ))).val)).val = _
  rw [signatureChosenCompactCartanEquiv_matrix E I F K P hθ D hD,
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

theorem signature_compact_complex_coordinates_ambient (t : I ⊕ K → ℂ) :
    signatureCompactCartanAmbient E I F K P D
      ((signatureChosenCompactCartanEquiv E I F K P D hθ hD).symm t) =
        Complex.I ⊗ₜ[ℝ] signatureRotation E I F K (fun i ↦ (t (.inl i)).re) (fun k ↦ (t (.inr k)).re) -
          (1 : ℂ) ⊗ₜ[ℝ] signatureRotation E I F K (fun i ↦ (t (.inl i)).im) (fun k ↦ (t (.inr k)).im) :=
  complexCartan_coordinate_decomposition (signatureChosenCompactCartanEquiv E I F K P D hθ hD)
    (signatureCompactCartanAmbient E I F K P D)
    (fun t ↦ signatureRotation E I F K (fun i ↦ t (.inl i)) (fun k ↦ t (.inr k)))
    (signature_compact_real_coordinates_ambient E I F K P hθ D hD) t

theorem signature_compact_coordinates_real_of_pure_imaginary (T : D.h)
    (Y : SignatureRealLieAlgebra E I F K)
    (hT : signatureCompactCartanAmbient E I F K P D T = Complex.I ⊗ₜ[ℝ] Y) :
    ∀ p, (signatureChosenCompactCartanEquiv E I F K P D hθ hD T p).im = 0 :=
  complexCartan_coordinates_real_of_pure_imaginary
    (signatureChosenCompactCartanEquiv E I F K P D hθ hD)
    (signatureCompactCartanAmbient E I F K P D)
    (fun t ↦ signatureRotation E I F K (fun i ↦ t (.inl i)) (fun k ↦ t (.inr k)))
    (signature_compact_real_coordinates_ambient E I F K P hθ D hD)
    (signatureRotation_coordinates_zero E I F K) T Y hT

end ClassicalFPP.SectionSix

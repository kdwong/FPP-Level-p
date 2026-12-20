import ClassicalFPP.SectionSixSignatureCoordinates
import ClassicalFPP.SectionSixMatrixWeights

/-! The original compact algebra in paired orthogonal matrix coordinates. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

theorem cartan_compact_iff_complexTheta_fixed
    {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    (P : CartanPair A₀ g₀) (X : ℂ ⊗[ℝ] g₀) :
    X ∈ P.k ↔ complexificationLieEquiv P.theta X = X := by
  have hfix : (fixedLieSubalgebra P.theta).toSubmodule =
      Module.End.eigenspace P.theta.toLinearMap 1 := by
    ext x
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact mem_fixedLieSubalgebra P.theta x
  change X ∈ (fixedLieSubalgebra P.theta).toSubmodule.baseChange ℂ ↔ _
  rw [hfix, ← Module.End.eigenspace_baseChange_of_flat, Module.End.mem_eigenspace_iff]
  simp only [map_one, one_smul]
  rfl

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem matrixTheta_eq_self_iff (c : J → Bool) (M : Matrix J J ℂ) :
    matrixTheta c M = M ↔ ∀ i j, c i ≠ c j → M i j = 0 := by
  constructor
  · intro h i j hij
    have hc : rowSign (c i) * rowSign (c j) = -1 := by
      cases hi : c i <;> cases hj : c j <;> simp_all [rowSign]
    have he : -M i j = M i j := by
      simpa only [matrixTheta, hc, neg_one_mul] using congrArg (fun N ↦ N i j) h
    have hz : (2 : ℂ) * M i j = 0 := by
      have := neg_eq_iff_add_eq_zero.mp he
      simpa only [two_mul] using this
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  · intro h
    ext i j
    change (rowSign (c i) * rowSign (c j)) * M i j = M i j
    by_cases hij : c i = c j
    · rw [hij]
      cases c j <;> simp [rowSign]
    · rw [h i j hij, mul_zero]

theorem orthogonalPairingRootVector_entry (opp : J → J) (ho : Function.Involutive opp)
    (i j : J) (hij : i ≠ opp j) :
    (orthogonalPairingRootVector opp ho i j).val i j = 1 := by
  change (Matrix.single i j (1 : ℂ) : Matrix J J ℂ) i j -
    (Matrix.single (opp j) (opp i) 1 : Matrix J J ℂ) i j = 1
  simp [Matrix.single_apply, Ne.symm hij]

theorem orthogonalPairingRootVector_ne_zero (opp : J → J) (ho : Function.Involutive opp)
    (i j : J) (hij : i ≠ opp j) :
    orthogonalPairingRootVector opp ho i j ≠ 0 := by
  intro hz
  have he := congrArg (fun X : skewAdjointMatricesLieSubalgebra
    (orthogonalPairingMatrix opp) ↦ X.val i j) hz
  rw [orthogonalPairingRootVector_entry opp ho i j hij] at he
  exact one_ne_zero he

theorem orthogonalPairingRootVector_theta (opp : J → J) (ho : Function.Involutive opp)
    (c : J → Bool) (hc : ∀ i, c (opp i) = c i) (i j : J) (hij : c i = c j) :
    matrixTheta c (orthogonalPairingRootVector opp ho i j).val =
      (orthogonalPairingRootVector opp ho i j).val := by
  rw [matrixTheta_eq_self_iff]
  intro k l hkl
  change (Matrix.single i j (1 : ℂ) : Matrix J J ℂ) k l -
    (Matrix.single (opp j) (opp i) 1 : Matrix J J ℂ) k l = 0
  have h₁ : ¬ (i = k ∧ j = l) := by
    rintro ⟨rfl, rfl⟩
    exact hkl hij
  have h₂ : ¬ (opp j = k ∧ opp i = l) := by
    rintro ⟨rfl, rfl⟩
    exact hkl (by rw [hc, hc, hij])
  simp [Matrix.single_apply, h₁, h₂]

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

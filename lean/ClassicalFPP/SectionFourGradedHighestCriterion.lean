import ClassicalFPP.SectionFourCoarseContentParabolic
import ClassicalFPP.SectionFourOriginalHighestNativeCriterion
import ClassicalFPP.SectionFourParabolicCharacterHighest

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct BigOperators

set_option maxHeartbeats 900000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (c : Fin n → ℝ) (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalAdaptedGradingParabolic n μ hμ c hc hadapt))
local notation "Q" => originalAdaptedGradingParabolic n μ hμ c hc hadapt
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c

/-- The actual Cartan tangent has the full prescribed native diagonal
matrix, including every original axis. -/
theorem originalAdaptedCartan_nativeTangent_diagonal (T : (D).h) :
    originalLeviNativeTangentMatrix n c (C.tangent T) =
      Matrix.diagonal (originalNativeCompactCartanCoordinates n T) := by
  have h := originalLeviNativeTangentMatrix_of_compact n c (C.tangent T) T.val
    (C.tangent_eq T)
  exact h.trans (Matrix.IsDiag.diagonal_diag T.property).symm

/-- Every positive compact tangent required in the original Levi
highest-weight definition has a strictly upper triangular native matrix. -/
theorem originalAdaptedCartan_nativeTangent_positive
    (Y : AlgebraicGroupLieAlgebra ℂ B)
    (hY : (Q).ambientPair.inclusion Y ∈
      (positiveRootSubalgebra (D).h (D).positiveElement).map (P).k.incl) :
    ∀ i j : Fin n, j ≤ i → originalLeviNativeTangentMatrix n c Y i j = 0 := by
  obtain ⟨Z, hZ, he⟩ := hY
  rw [originalLeviNativeTangentMatrix_of_compact n c Y Z he.symm]
  exact originalNativeCompact_positive_matrix_upper n Z hZ

/-- Standard matrix highest-vector equations imply the actual original
Levi highest-weight condition, with the identical nonzero vector. -/
theorem originalAdaptedCartan_highest_of_native_matrix
    (τ : LeviCompactType B) (ξ : C.Weight) (v : Fin τ.dim → ℂ) (hv : v ≠ 0)
    (hdiag : ∀ (Y : AlgebraicGroupLieAlgebra ℂ B) (a : Fin n → ℂ),
      originalLeviNativeTangentMatrix n c Y = Matrix.diagonal a →
        (letI := τ.action; RationalComodule.lieAction (Fin τ.dim → ℂ)) Y v =
          (∑ i, originalNativeCompactWeightCoordinates n ξ i * a i) • v)
    (hupper : ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
      (∀ i j : Fin n, j ≤ i → originalLeviNativeTangentMatrix n c Y i j = 0) →
        (letI := τ.action; RationalComodule.lieAction (Fin τ.dim → ℂ)) Y v = 0) :
    C.IsLeviHighestWeight τ ξ := by
  letI := τ.action
  refine ⟨v, hv, ?_, ?_⟩
  · intro T
    have ht := hdiag (C.tangent T) (originalNativeCompactCartanCoordinates n T)
      (originalAdaptedCartan_nativeTangent_diagonal n μ hμ c hc hadapt C T)
    rw [← originalNativeCompactWeight_eval_coordinates n ξ T] at ht
    exact ht
  · intro Y hY
    exact hupper Y (originalAdaptedCartan_nativeTangent_positive n μ hμ c hc hadapt Y hY)

/-- The original Levi highest-weight condition gives the native matrix
highest-vector equations on the identical nonzero vector. -/
theorem originalAdaptedCartan_native_matrix_of_highest
    (τ : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c))
    (ξ : C.Weight) (hξ : C.IsLeviHighestWeight τ ξ) :
    ∃ v, OriginalNativeMatrixHighestVector c τ.action
      (originalNativeCompactWeightCoordinates n ξ) v := by
  change Module.Dual ℂ (originalNativeCompactCartan n) at ξ
  obtain ⟨v, hv, hcart, hpos⟩ := hξ
  letI := τ.action
  refine ⟨v, hv, ?_, ?_⟩
  · intro Y a hY
    let Z := originalLeviCompactTangent n c Y
    have hZ : originalNativeCompactLieEquiv n Z = Matrix.diagonal a :=
      (originalLeviNativeTangentMatrix_of_compact n c Y Z
        (originalLeviCompactTangent_inclusion n c Y)).symm.trans hY
    let T : originalNativeCompactCartan n := ⟨Z, by
      change (originalNativeCompactLieEquiv n Z).IsDiag
      rw [hZ]
      exact Matrix.isDiag_diagonal a⟩
    have hT : C.tangent T = Y := by
      apply originalCompactLeviAmbient_inclusion_injective n c
      have ht := C.tangent_eq T
      change (originalCompactLeviAmbientPair n c).inclusion (C.tangent T) = Z.val at ht
      exact ht.trans (originalLeviCompactTangent_inclusion n c Y).symm
    have hcoord : originalNativeCompactCartanCoordinates n T = a := by
      change (originalNativeCompactLieEquiv n Z).diag = a
      rw [hZ, Matrix.diag_diagonal]
    have ht := hcart T
    rw [hT] at ht
    have hw : ξ T = ∑ i, originalNativeCompactWeightCoordinates n ξ i * a i := by
      simpa only [hcoord] using originalNativeCompactWeight_eval_coordinates n ξ T
    exact ht.trans (congrArg (fun z : ℂ ↦ z • v) hw)
  · intro Y hY
    let Z := originalLeviCompactTangent n c Y
    have hZ : Z ∈ positiveRootSubalgebra (originalNativeCompactCartan n)
        (originalNativeCompactWeightData n).positiveElement := by
      apply originalNativeCompact_positive_of_strictUpper n Z
      have hm := originalLeviNativeTangentMatrix_of_compact n c Y Z
        (originalLeviCompactTangent_inclusion n c Y)
      simpa only [hm] using hY
    apply hpos Y
    exact ⟨Z, hZ, (originalLeviCompactTangent_inclusion n c Y).symm⟩

end ClassicalFPP.SectionFour

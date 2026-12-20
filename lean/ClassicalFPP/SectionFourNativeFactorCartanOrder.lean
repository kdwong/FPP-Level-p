import ClassicalFPP.SectionFourCoarseFactorPositiveCartan
import ClassicalFPP.SectionFourOriginalNativeOrderedProjection

/-! The full local native Lie and Cartan equivalences in the actual chosen height order. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

/-- Reindexing preserves the full diagonal Cartan, including its center. -/
def matrixDiagonalReindexLieEquiv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    matrixDiagonalLie n ≃ₗ⁅ℂ⁆ matrixDiagonalLie n where
  toFun H := ⟨Matrix.reindexLieEquiv σ H.val, fun i j hij ↦
    H.property (fun he ↦ hij (σ.symm.injective he))⟩
  invFun H := ⟨(Matrix.reindexLieEquiv σ).symm H.val, fun i j hij ↦
    H.property (fun he ↦ hij (σ.injective he))⟩
  left_inv H := Subtype.ext ((Matrix.reindexLieEquiv σ).symm_apply_apply H.val)
  right_inv H := Subtype.ext ((Matrix.reindexLieEquiv σ).apply_symm_apply H.val)
  map_add' H T := Subtype.ext ((Matrix.reindexLieEquiv σ).map_add H.val T.val)
  map_smul' z H := Subtype.ext ((Matrix.reindexLieEquiv σ).map_smul z H.val)
  map_lie' {H T} := Subtype.ext ((Matrix.reindexLieEquiv σ).map_lie H.val T.val)

private theorem gradingNativeCartan_square (p q : ℕ) (t : Fin (p + q) → ℝ)
    (a : ℝ) (ha : 0 < a) (ht : t = compactFactorSignedLevel p q a) :
    (matrixDiagonalLie (p + q)).incl.comp (originalNativeFactorCartanEquiv p q a ha).toLieHom =
      (originalGradingNativeLieEquiv p q t a ha ht).toLieHom.comp
        (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi (p + q) t)) := by
  subst t
  rfl

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "t" => c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl
local notation "σ" => contentLocalNativeHeightOrder c a ha μ hμ

/-- The genuine full matrix equivalence of the local factor, in the
increasing order of its inherited original heights. -/
def contentLocalNativeOrderedFactorLieEquiv :
    originalRotationLeviLie m (t) ≃ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ :=
  (contentLocalNativeFactorLieEquiv c a ha).trans (Matrix.reindexLieEquiv (σ).symm)

def contentLocalNativeOrderedFactorCartanEquiv :
    originalNativeFullCartan m ≃ₗ⁅ℂ⁆ matrixDiagonalLie m :=
  (originalNativeFactorCartanEquiv p q a ha).trans (matrixDiagonalReindexLieEquiv m (σ).symm)

/-- The local full-Cartan equivalence is the restriction of the same
actual native Lie equivalence, rather than a compact-weight identification. -/
theorem contentLocalNativeOrderedFactorCartan_square :
    (matrixDiagonalLie m).incl.comp
        (contentLocalNativeOrderedFactorCartanEquiv c a ha μ hμ).toLieHom =
      (contentLocalNativeOrderedFactorLieEquiv c a ha μ hμ).toLieHom.comp
        (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi m (t))) := by
  apply LieHom.ext
  intro H
  exact congrArg (Matrix.reindexLieEquiv (σ).symm)
    (DFunLike.congr_fun (gradingNativeCartan_square p q (t) a ha
      (contentLocalProductAxes_factor_grading c a ha)) H)

/-- The inherited positive element has precisely the already chosen
strictly increasing native matrix heights. -/
theorem contentLocalNativeOrderedFactorCartan_positiveElement :
    (contentLocalNativeOrderedFactorCartanEquiv c a ha μ hμ
      (originalNativeFullCartanParameter m (contentLocalOriginalPositiveVector c a ha μ))).val =
      Matrix.diagonal (fun i ↦ (contentLocalNativePositiveHeight c a ha μ ((σ) i) : ℂ)) := by
  change Matrix.reindexLieEquiv (σ).symm
    (originalNativePositiveLieEquiv p q a ha
      ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi m
        (compactFactorSignedLevel p q a)))
        (originalNativeFullCartanParameter m (contentLocalOriginalPositiveVector c a ha μ)))) = _
  rw [originalNativePositiveLieEquiv_fullCartan, originalNativeFullCartanCoordinates_parameter]
  ext i j
  change Matrix.diagonal (fun k ↦ ((compactFactorSigns p q k : ℝ) : ℂ) *
      (contentLocalOriginalPositiveVector c a ha μ k : ℂ)) ((σ) i) ((σ) j) =
    Matrix.diagonal (fun k ↦ (contentLocalNativePositiveHeight c a ha μ ((σ) k) : ℂ)) i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact (Complex.ofReal_mul _ _).symm
  · rw [Matrix.diagonal_apply_ne _ (fun he ↦ hij ((σ).injective he)),
      Matrix.diagonal_apply_ne _ hij]

end ClassicalFPP.SectionFour

import ClassicalFPP.SectionFourSplitFlagHaar

/-! The normalized parabolic evaluation identity on the split real flag. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} {c : Fin n → ℝ}

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

/-- Evaluation of the inducing differential along the real parabolic
tangent uses the differential of the actual normalizing character. -/
theorem SplitFlagSmoothScheme.parameterEvaluation_realTangent
    (F : SplitFlagSmoothScheme c) {J : Type} [Fintype J]
    (a : J → ℝ) (t : J → ℂ) (V : Representations (lemma47SplitLeviPair c))
    (Y : F.RealParabolicLie) :
    let N := lemma47SplitNormalizedData c
    let χ := lemma47SplitDeterminantParameters c a t
    let X := (N.parameterFunctor χ (originalSymplecticCartanPair n).preservesBracket).obj V
    let ev := N.parameterEvaluation (originalSymplecticCartanPair n).preservesBracket χ V
    let p := lemma47SplitRealParabolicTangent c (F.parabolicRealLieEquiv Y)
    ∀ v : X.V, ev (X.action p.val v) =
      V.action (N.parabolicData.projection p) (ev v) +
        deriv (fun r : ℝ ↦ (F.normalizationCharacter a t (F.parabolicRealExp (r • Y)) : ℂ)) 0 • ev v := by
  intro N χ X ev p v
  have h :
      deriv (fun r : ℝ ↦ (F.normalizationCharacter a t (F.parabolicRealExp (r • Y)) : ℂ)) 0 =
        N.halfDensity.differential p + χ.differential p :=
    (F.normalization_hasDerivAt a t Y).deriv
  rw [h]
  exact N.parameterEvaluation_action (originalSymplecticCartanPair n).preservesBracket χ V p v

end ClassicalFPP.SectionFour

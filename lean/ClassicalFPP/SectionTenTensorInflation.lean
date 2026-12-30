import ClassicalFPP.ParabolicRationalNormalization
import ClassicalFPP.SectionTenCoinducedTransport

/-! Normalization of the parabolic action on a tensor product can be
tested on elementary tensors and evaluated compact actions. -/
noncomputable section
open LieAlgebra
open scoped TensorProduct
namespace ClassicalFPP.SectionTen
open RationalComodule

variable {A g B V W : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

set_option maxHeartbeats 380000

private theorem shift_comp {U D : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup D] [Module ℂ D] (e : U →ₗ[ℂ] D) (d : B) :
    (e.rTensor B).comp (shift U d) = TensorProduct.map e ((LinearMap.mul ℂ B).flip d) := by
  apply TensorProduct.ext'
  intro u b
  simp only [LinearMap.comp_apply, shift, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    TensorProduct.map_tmul]

/-- It suffices that the action on each elementary tensor acquires the
trace of the radical infinitesimally and its determinant on the compact group. -/
theorem tensor_inflation (hB : AlgebraicPointsSeparate B)
    (Z : Representations.{0} Q.leviPair) (T : Representations.{0} Q.parabolicPair)
    (i : V ⊗[ℂ] W ≃ₗ[ℂ] Z.V) (e : Z.V ≃ₗ[ℂ] T.V)
    (ha : ∀ (x : Q.q) (v : V) (w : W), T.action x (e (i (v ⊗ₜ[ℂ] w))) =
      e (Z.action (Q.projection x) (i (v ⊗ₜ[ℂ] w)) +
        LinearMap.trace ℂ Q.u (Q.radicalAction x) • i (v ⊗ₜ[ℂ] w)))
    (hk : ∀ (p : B →ₐ[ℂ] ℂ) (v : V) (w : W), atPoint p T.coaction (e (i (v ⊗ₜ[ℂ] w))) =
      e (p Q.determinantCharacter • atPoint p Z.coaction (i (v ⊗ₜ[ℂ] w)))) :
    Q.IsNormalizedInflation Z T := by
  refine ⟨e, ?_, ?_⟩
  · intro x z
    obtain ⟨z, rfl⟩ := i.surjective z
    have he : (T.action x).comp (e.toLinearMap.comp i.toLinearMap) =
        e.toLinearMap.comp ((Z.action (Q.projection x) +
          LinearMap.trace ℂ Q.u (Q.radicalAction x) • LinearMap.id).comp i.toLinearMap) := by
      apply TensorProduct.ext'
      intro v w
      exact ha x v w
    exact LinearMap.congr_fun he z
  · have hc : e.toLinearMap.rTensor B ∘ₗ (Q.normalizedLevi Z).coact =
        T.coact ∘ₗ e.toLinearMap := by
      refine colinear_of_algebraicPoints hB
        (c := (Q.normalizedLevi Z).coaction) (d := T.coaction) e.toLinearMap ?_
      intro p z
      obtain ⟨z, rfl⟩ := i.surjective z
      have he : e.toLinearMap.comp ((atPoint p (Q.normalizedLevi Z).coaction).comp i.toLinearMap) =
          (atPoint p T.coaction).comp (e.toLinearMap.comp i.toLinearMap) := by
        apply TensorProduct.ext'
        intro v w
        change e (atPoint p (Q.normalizedLevi Z).coaction (i (v ⊗ₜ[ℂ] w))) =
          atPoint p T.coaction (e (i (v ⊗ₜ[ℂ] w)))
        rw [Q.normalizedLevi_atPoint_action]
        exact (hk p v w).symm
      exact LinearMap.congr_fun he z
    rw [Q.normalizedLevi_coact] at hc
    exact hc.symm.trans (congrArg (fun L ↦ LinearMap.comp L Z.coact)
      (shift_comp e.toLinearMap Q.determinantCharacter))

end ClassicalFPP.SectionTen

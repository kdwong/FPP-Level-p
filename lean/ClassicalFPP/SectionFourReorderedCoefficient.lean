import ClassicalFPP.SplitFibreComparison
import ClassicalFPP.SectionFourReorderedCoordinates

/-! Comparison of the actual plane, line and residual tensor before
and after reordering the positive grades. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 130000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour

private theorem signLine_action_zero {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
    (χ : PairCharacter P) (hχ : χ.differential = 0) (Y : g) (z : ℂ) :
    (pairCharacterTwist χ (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ))).action Y z = 0 := by
  refine (pairCharacterTwist_action χ
    (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ)) Y z).trans ?_
  rw [hχ]
  change (0 : ℂ) + (0 : ℂ) • z = 0
  simp

open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}

variable {m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
    (u : Lemma47SplitBlock R j b → ℝ) (hu : ∀ i, 0 < u i) (hf : Function.Injective u)

local notation "x" => lemma47SplitAxis I e d
local notation "y" => lemma47SplitAxis I e u

open RealPlane

include hd he hu hf

private theorem same_plane_factor (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (i : Fin R) :
    SameSplitCoefficient (lemma47SplitInducingPlane e d hd he k hk i)
      (lemma47SplitInducingPlane e u hu hf k hk i) := by
  refine ⟨LinearEquiv.refl ℂ planeDiscreteCarrier, ?_, ?_⟩
  · intro p q h z
    exact (lemma47SplitDiscretePlaneModule_atPoint I e u hu hf (.inl i) (Equiv.refl _)
      (k i) (hk i) q z).trans ((congrArg (fun r ↦ atPoint r
        (planeDiscreteRationalModule (k i) (hk i)).coaction z)
          (reordered_plane_point e d hd he u hu hf p q (same_split_matrices p q h) i).symm).trans
        (lemma47SplitDiscretePlaneModule_atPoint I e d hd he (.inl i) (Equiv.refl _)
          (k i) (hk i) p z).symm)
  · intro Y X h z
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
      (planeDiscreteRationalModule (k i) (hk i)).action (planeTracelessProjection M) z)
      (reordered_line_plane_lie e d hd he u hu hf Y X h (.inl i))

set_option maxHeartbeats 520000 in
private theorem same_line_factor (a : ℕ) (i : Fin j ⊕ Fin b) :
    SameSplitCoefficient (lemma47SplitInducingLine e d hd he a i)
      (lemma47SplitInducingLine e u hu hf a i) := by
  refine ⟨LinearEquiv.refl ℂ ℂ, ?_, ?_⟩
  · intro p q h z
    let k := Sum.elim (fun _ : Fin j ↦ a) (fun _ : Fin b ↦ a - 1) i
    exact (lemma47SplitLineParity_atPoint I e u hu hf (.inr i) k q z).trans
      ((congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M default default ^ k • z)
        (reordered_positive_block e d hd he u hu hf p q (same_split_matrices p q h) (.inr i)).symm).trans
         (lemma47SplitLineParity_atPoint I e d hd he (.inr i) k p z).symm)
  · intro Y X _ z
    let k := Sum.elim (fun _ : Fin j ↦ a) (fun _ : Fin b ↦ a - 1) i
    exact (signLine_action_zero (lemma47SplitLineParity I e u hu hf (.inr i) k) rfl Y z).trans
      (signLine_action_zero (lemma47SplitLineParity I e d hd he (.inr i) k) rfl X z).symm

variable (H : Representations.{0} (originalSymplecticCartanPair m).pairCoordinates)

private theorem same_residual_factor :
    SameSplitCoefficient (lemma47SplitResidualModule I e d hd he (Equiv.refl (Fin m)) H)
      (lemma47SplitResidualModule I e u hu hf (Equiv.refl (Fin m)) H) := by
  refine ⟨LinearEquiv.refl ℂ H.V, ?_, ?_⟩
  · intro p q h z
    exact (lemma47SplitResidualModule_atPoint I e u hu hf (Equiv.refl _) H q z).trans
      ((congrArg (fun r ↦ atPoint r H.coaction z) (reordered_residual_point e d hd he u hu hf p q (same_split_matrices p q h)).symm).trans
        (lemma47SplitResidualModule_atPoint I e d hd he (Equiv.refl _) H p z).symm)
  · intro Y X h z
    have hh : lemma47SplitResidualOriginalLieProjection I e u hu (Equiv.refl (Fin m)) Y =
        lemma47SplitResidualOriginalLieProjection I e d hd (Equiv.refl (Fin m)) X := by
      unfold lemma47SplitResidualOriginalLieProjection
      simp only [LieHom.comp_apply, reordered_residual_lie e d hd u hu Y X h]
    exact congrArg (fun Z ↦ H.action Z z) hh

/-- Reordering the fine grades preserves the full inducing representation. -/
theorem reordered_inducing_coefficient (a : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) :
    ∃ f, (fullLeviFibre x (lemma47SplitInducingCoefficient e d hd he a k hk H)).Identifies
      (fullLeviFibre y (lemma47SplitInducingCoefficient e u hu hf a k hk H)) f := by
  apply SameSplitCoefficient.identifies
  · unfold lemma47SplitInducingCoefficient
    refine MatchThrough.product (fun i ↦ same_plane_factor e d hd he u hu hf k hk i) ?_
    refine MatchThrough.product (fun i ↦ same_line_factor e d hd he u hu hf a (.inl i)) ?_
    exact MatchThrough.product (fun i ↦ same_line_factor e d hd he u hu hf a (.inr i))
      (same_residual_factor e d hd he u hu hf H)
  · exact fun i j ↦ ⟨splitAxis_const_on_fibres e d hd he u i j,
      splitAxis_const_on_fibres e u hu hf d i j⟩

end ClassicalFPP.SectionFour

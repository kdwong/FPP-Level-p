import ClassicalFPP.SectionFourSplitInducingFactorCoordinates

/-! Triviality of the inducing action on a split line exchange. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance] LieRing.ofAssociativeRing

variable {n m R j b : ℕ}
  (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ x, 0 < d x) (he : Function.Injective d)

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "I" => (@lemma47SplitBlockAxes R j b)
local notation "w" => lemma47SplitAxis I e d
local notation "L" => lemma47SplitLeviPair w
local notation "M" => (originalSymplecticCartanPair m).algebraicPair
local notation "l" => lemma47OriginalSplitLeviLie n w

/-- The Lie action on the inducing coefficient is determined by the
residual projection and the derived projections on the discrete planes. -/
theorem lemma47SplitInducingCoefficient_action_eq_of_derivedProjections
    (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (H : PairModule M) (X Y : l)
    (hplane : ∀ i : Fin R,
      lemma47SplitDerivedPlaneProjection I e d hd he (.inl i) (Equiv.refl (Fin 2)) X =
      lemma47SplitDerivedPlaneProjection I e d hd he (.inl i) (Equiv.refl (Fin 2)) Y)
    (hres : lemma47SplitFibreLieHom w 0 X = lemma47SplitFibreLieHom w 0 Y) :
    (lemma47SplitInducingCoefficient e d hd he A k hk H).action X =
      (lemma47SplitInducingCoefficient e d hd he A k hk H).action Y := by
  let T := lemma47SplitInducingFactors e d hd he A k hk H
  let Z := lemma47SplitInducingCoefficient e d hd he A k hk H
  have hP (i : Fin R) :
      (lemma47SplitInducingPlane e d hd he k hk i).action X =
        (lemma47SplitInducingPlane e d hd he k hk i).action Y := by
    exact congrArg (planeDiscreteRationalModule (k i) (hk i)).action (hplane i)
  have hS (i : Fin j ⊕ Fin b) :
      (lemma47SplitInducingLine e d hd he A i).action X =
        (lemma47SplitInducingLine e d hd he A i).action Y := by
    ext v
    simp only [pairCharacterTwist_action]
    rfl
  have hH : (lemma47SplitResidualModule I e d hd he (Equiv.refl (Fin m)) H).action X =
      (lemma47SplitResidualModule I e d hd he (Equiv.refl (Fin m)) H).action Y := by
    have h : lemma47SplitResidualLieProjection I e d hd X = lemma47SplitResidualLieProjection I e d hd Y := by
      apply Subtype.ext
      change (Matrix.reindexAlgEquiv ℂ ℂ (lemma47ZeroSplitFibreEquiv I e d hd).symm)
        (lemma47SplitFibreLieHom w 0 X) =
        (Matrix.reindexAlgEquiv ℂ ℂ (lemma47ZeroSplitFibreEquiv I e d hd).symm)
          (lemma47SplitFibreLieHom w 0 Y)
      rw [hres]
    change H.action (lemma47SplitResidualOriginalLieProjection I e d hd (Equiv.refl (Fin m)) X) =
      H.action (lemma47SplitResidualOriginalLieProjection I e d hd (Equiv.refl (Fin m)) Y)
    unfold lemma47SplitResidualOriginalLieProjection
    simp only [LieHom.comp_apply, h]
  let SameAction (D : PairModule L) : Prop := D.action X = D.action Y
  have hT : ∀ i, (T i).action X = (T i).action Y := by
    change ∀ i, SameAction (T i)
    intro i
    induction i using Fin.lastCases with
    | last =>
      dsimp only [T, lemma47SplitInducingFactors]
      rw [Fin.snoc_last]
      exact hH
    | cast i =>
      induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left i =>
          dsimp only [T, lemma47SplitInducingFactors]
          rw [Fin.snoc_castSucc, Fin.append_left, Fin.append_left]
          exact hP i
        | right i =>
          dsimp only [T, lemma47SplitInducingFactors]
          rw [Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
          exact hS (.inl i)
      | right i =>
        dsimp only [T, lemma47SplitInducingFactors]
        rw [Fin.snoc_castSucc, Fin.append_right]
        exact hS (.inr i)
  obtain ⟨F, _, hF⟩ := lemma47SplitInducingCoefficient_indexedCoordinates e d hd he A k hk H
  have hAct : piTensorProductDifferential (fun i ↦ (T i).action.toLinearMap) X =
      piTensorProductDifferential (fun i ↦ (T i).action.toLinearMap) Y := by
    apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top (R := ℂ) (s := fun i ↦ (T i).V))
    intro v
    simp [piTensorProductDifferential_tprod, hT]
  apply LinearMap.ext
  intro v
  apply F.injective
  change F (Z.action X v) = F (Z.action Y v)
  rw [hF, hF, hAct]

/-- The whole inducing coefficient is annihilated by an element of the
fine split Levi whose matrix projections on the residual and discrete
plane factors vanish. Its parity characters have zero Lie action. -/
theorem lemma47SplitInducingCoefficient_action_eq_zero
    (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (H : PairModule M)
    (X : l)
    (hplane : ∀ i : Fin R, lemma47SplitFibreLieHom w (d (.inl i)) X = 0)
    (hres : lemma47SplitFibreLieHom w 0 X = 0) :
    (lemma47SplitInducingCoefficient e d hd he A k hk H).action X = 0 := by
  have h := lemma47SplitInducingCoefficient_action_eq_of_derivedProjections
    e d hd he A k hk H X 0
  simp only [map_zero] at h
  apply h
  · intro i
    unfold lemma47SplitDerivedPlaneProjection
    change planeTracelessProjection ((Matrix.reindexAlgEquiv ℂ ℂ (Equiv.refl (Fin 2)))
      ((Matrix.reindexAlgEquiv ℂ ℂ (lemma47PositiveSplitFibreEquiv I e d hd he (.inl i)).symm)
        (lemma47SplitFibreLieHom w (d (.inl i)) X))) = 0
    rw [hplane i, map_zero, map_zero, map_zero]
  · exact hres


end ClassicalFPP.SectionFour

import AlgebraicFPP.Symplectic.QuaternionicCoarseData
import ClassicalFPP.SectionThreeAlgebraicTemperedSelection

/-! The positive Langlands condition at a coarser ordinary induction stage.
The compact part of the coefficient is fixed, and the split character is
specified by its restriction to the fine parabolic. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable {A₀ B C g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {coarse fine : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀)}
  {Kc : GKCoordinates B coarse} [Kc.Presentation]
  {Kf : GKCoordinates C fine} [Kf.Presentation]
  {Nc : OrdinaryInduction.NormalizedData P.pairCoordinates Kc}
  {Nf : OrdinaryInduction.NormalizedData P.pairCoordinates Kf}

def OrdinaryKnappSteinCoarseStage.Positive
    (stage : OrdinaryKnappSteinCoarseStage P.pairCoordinates coarse fine Kc Kf Nc Nf)
    (D : CompactWeightData P) (Z : Representations.{0} Kf)
    (χf : PairCharacter Nf.parabolicData.parabolicPair)
    {E : Type} [AddCommGroup E] [Module ℂ E] (φ : Z.V →ₗ[ℂ] E)
    (X Y : Representations.{0} P.pairCoordinates) (ev : X.V →ₗ[ℂ] E)
    (R : Prop) (T : R → (X ⟶ Y)) : Prop :=
  let U₀ := (stage.inner.parameterFunctor stage.zeroCharacter stage.coarse_bracket).obj Z
  ∀ χ : PairCharacter Nc.parabolicData.parabolicPair,
    χ.value = 1 →
    (∀ A, χ.differential (stage.fineInclusion A) = χf.differential A) →
    let O := Nc.parameterFunctor χ P.preservesBracket
    ∀ e : X ≅ O.obj U₀,
      φ.comp ((stage.inner.parameterEvaluation stage.coarse_bracket stage.zeroCharacter Z).comp
        ((Nc.parameterEvaluation P.preservesBracket χ U₀).comp
          (Representations.linearMap e.hom))) = ev →
      ∀ h : R, ∀ {U : Representations.{0} Kc} (j : U ⟶ U₀), U.IsIrreducible →
        (∃ p : U₀ ⟶ U, j ≫ p = 𝟙 U) →
          SectionThree.PositiveLanglandsImage D (O.map j ≫ e.inv ≫ T h)

end ClassicalFPP.SectionFive

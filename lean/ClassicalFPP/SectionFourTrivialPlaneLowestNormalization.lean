import ClassicalFPP.SectionFourTrivialPrescribedWallRestriction
import ClassicalFPP.SectionFourTrivialPrescribedPlaneLineStages
import ClassicalFPP.SectionFourTrivialPlaneWallLie
import ClassicalFPP.SectionFourTrivialPlaneOrthogonalTypes

noncomputable section

open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups

open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "r" => n + 1
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "signedWeight" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp
private local instance (s : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_complexification

/-- The relative Knapp--Stein operator has equal inducing evaluations
on the lowest active plane degree. -/
def PrescribedPlaneLowestNormalization
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d) (S : Finset (Fin b))
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u w : Fin (n + 1) ⊕ Fin (n + 1),
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) w →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) w)
    (i : Fin (complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e))).card) (t : J → ℂ) (v : ℂ)
    (p : Fin R) (q : Fin b) (sgn : Bool)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))
    (k : ℕ)
    (T : prescribedWallRelativeStandardModule e d hd he S s href Z i false t v ⟶
      prescribedWallRelativeStandardModule e d hd he S s href Z i true t v) : Prop :=
  let V₀ := prescribedWallRelativeStandardModule e d hd he S s href Z i false t v
  let ev₀ := prescribedWallRelativeEvaluation e d hd he S s href Z i false t v
  let ev₁ := prescribedWallRelativeEvaluation e d hd he S s href Z i true t v
  let frame := prescribedPlaneLineFrame e p q
  let ε := prescribedPlaneLineSign e p sgn
  let y := s.descendingWall i
  let axis (j : Fin 3) := exchangeSignedAxes ε (Sum.inl (frame (Sum.inl j)))
  ∀ hc : ∀ u w : Fin 3, signedWeight y (axis u) = signedWeight y (axis w),
    ∀ {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
      [LieRingModule compactLie U] [LieModule ℂ compactLie U]
      [LieModule.IsIrreducible ℂ compactLie U]
      (u₀ : U) (_ : compact_sl2.HasPrimitiveVectorWith u₀ (2 * (k : ℂ)))
      (F : U →ₗ[ℂ] V₀.V),
      (∀ (A : compactLie) z, F ⁅A,z⁆ =
        V₀.action (lemma47PlaneLineWallLie frame ε y hc A.val) (F z)) →
      ∀ z, ev₁ (Representations.linearMap T (F z)) = ev₀ (F z)

end ClassicalFPP.SectionFour

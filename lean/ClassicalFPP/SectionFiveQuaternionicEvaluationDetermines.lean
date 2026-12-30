import ClassicalFPP.SectionFiveQuaternionicStagedEvaluationMaps
import ClassicalFPP.SectionFiveQuaternionicOrdinaryParabolic

noncomputable section
open CategoryTheory LieAlgebra Representation
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Evaluation distinguishes compact intertwiners into the given joint module. -/
def CompactEvaluationDetermines {A g W : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [AddCommMonoid W] [Module ℂ W]
    {P : GKCoordinates A g} [P.Presentation] (S : Representations.{0} P) (E : S.V →ₗ[ℂ] W) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A V),
    letI := c
    letI := S.coaction
    ∀ f g : TauCeti.Comodule.Hom ℂ A V S.V, (∀ z, E (f z) = E (g z)) → f = g

private theorem normalizedDetermines {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (hs : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤) :
    CompactEvaluationDetermines ((N.parameterFunctor χ hP).obj Z) (N.parameterEvaluation hP χ Z) := by
  intro V _ _ c
  exact normalizedEvaluation_compact_injective N hP χ Z hs c

private theorem coordinatesDetermine {A g W U : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [AddCommMonoid W] [Module ℂ W] [AddCommMonoid U] [Module ℂ U]
    {P : GKCoordinates A g} [P.Presentation] (S : Representations.{0} P) (E : S.V →ₗ[ℂ] W) (k : W ≃ₗ[ℂ] U)
    (h : CompactEvaluationDetermines S E) : CompactEvaluationDetermines S (k.toLinearMap.comp E) := by
  intro V _ _ c f g he
  exact h V c f g fun z ↦ k.injective (he z)

open ClassicalFPP.SectionSix
variable (s m : ℕ) (c d : Fin s → ℝ)
local notation "aL" => quaternionicResidualOrdinaryLevi s m c
local notation "bL" => quaternionicResidualOrdinaryLevi s m d
local notation "aK" => quaternionicResidualOrdinaryCompactCoordinates s m c
local notation "bK" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "aP" => quaternionicResidualOrdinaryLeviPair s m c
local notation "bP" => quaternionicResidualOrdinaryLeviPair s m d
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

private local instance (v : Fin s → ℝ) : CommRing (quaternionicResidualOrdinaryCompactCoordinates s m v) := inferInstance
private local instance (v : Fin s → ℝ) : Algebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m v) := inferInstance
private local instance (v : Fin s → ℝ) : Module ℂ (quaternionicResidualOrdinaryCompactCoordinates s m v) := Algebra.toModule
private local instance (v : Fin s → ℝ) : HopfAlgebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m v) := inferInstance

set_option maxHeartbeats 3500000 in
/-- At the intermediate Levi, evaluation distinguishes compact intertwiners
into the normalized induction at zero. -/
theorem quaternionicCoarseZeroEvaluation_determines
    (D : QuaternionicOrdinaryCoarseStage s m c) (lam : Weight s)
    (hs : D.inner.parabolicData.parabolic.toSubmodule ⊔
        (aP).inclusion.range.toSubmodule = ⊤) :
    CompactEvaluationDetermines (quaternionicCoarseZeroInduction s m c D lam)
      (D.inner.parameterEvaluation D.coarse_bracket D.zeroCharacter
        (quaternionicResidualOrdinaryNormalizedCoefficient s m lam 0)) := by
  exact normalizedDetermines D.inner D.coarse_bracket D.zeroCharacter
    (quaternionicResidualOrdinaryNormalizedCoefficient s m lam 0) hs

set_option maxHeartbeats 3500000 in
/-- In every chamber the common tensor coordinates of evaluation determine
a compact intertwiner into the standard module. -/
theorem quaternionicChamberEvaluation_determines
    (lam : Weight s) (x : Fin s → ℝ) (a : QuaternionicOrdinaryChamber s) :
    CompactEvaluationDetermines (quaternionicChamberStandardModule s m lam x a)
      (quaternionicChamberEvaluation s m lam x a) := by
  let N := quaternionicResidualOrdinaryNormalizedData s m (quaternionicResidualRegularParameters s)
  let degrees := quaternionicChamberDegrees a lam
  let χ := quaternionicResidualOrdinaryStandardParameters s m degrees (quaternionicChamberExponents a x)
  let Z := quaternionicResidualOrdinarySymmetricCoefficient s m degrees
  have hSpan : (quaternionicResidualOrdinaryParabolic s m
      (quaternionicResidualRegularParameters s)).toSubmodule ⊔
        (originalQuaternionicSymplecticCartanPair (s + m) s).inclusion.range.toSubmodule = ⊤ := by
    rw [(originalQuaternionicSymplecticCartanPair (s + m) s).range_eq_fixed]
    exact quaternionicResidualOrdinaryParabolic_compact_sum s m (quaternionicResidualRegularParameters s)
  let hP := (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket
  exact coordinatesDetermine (W := Z.V)
    (U := ⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) ((N.parameterFunctor χ hP).obj Z) (N.parameterEvaluation hP χ Z)
    (quaternionicChamberFibreCoordinates s m lam a) (normalizedDetermines N hP χ Z hSpan)

end ClassicalFPP.SectionFive

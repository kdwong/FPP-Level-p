import ClassicalFPP.SectionFiveQuaternionicKnappSteinInput
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRestriction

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

open CategoryTheory.Limits
open ClassicalFPP.SectionSix

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

private local instance chamberFibreAddGroup (lam : Fin s → ℕ) :
    AddCommGroup (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option maxHeartbeats 1200000 in
/-- Choose the induction in stages together with its evaluation formula
and the positive-image theorem on every irreducible tempered summand.
These properties must concern the same choice of the stages isomorphism. -/
theorem quaternionicChamber_positive_summands {Λ : Type}
    (lam : Weight s) (x : Λ → Fin s → ℝ) (p₀ : Λ) (a : QuaternionicOrdinaryChamber s)
    (F : AlgebraicKnappSteinFamily (quaternionicChamberStandardFamily s m lam x))
    (hp : QuaternionicPositiveLanglandsInput s m lam x F)
    (hpos : (∀ i, 0 ≤ quaternionicChamberExponents a (x p₀) i) ∧
      Monotone (quaternionicChamberExponents a (x p₀)))
    (hlong : F.regular p₀ a (quaternionicOppositeChamber s a)) :
    let X := quaternionicChamberStandardFamily s m lam x p₀ a
    let degrees := quaternionicChamberDegrees a lam
    let c := quaternionicChamberExponents a (x p₀)
    (∃ stage : QuaternionicOrdinaryCoarseStage s m c,
      ∃ χ : PairCharacter (quaternionicResidualOrdinaryNormalizedData s m c).parabolicData.parabolicPair,
        χ.value = 1 ∧
        (∀ v : quaternionicResidualOrdinaryParabolic s m (quaternionicResidualRegularParameters s),
          χ.differential (stage.fineInclusion v) =
            (quaternionicResidualOrdinaryStandardParameters s m 0 c).differential v) ∧
        let Z₀ := quaternionicResidualOrdinaryNormalizedCoefficient s m degrees 0
        let U₀ := quaternionicCoarseZeroInduction s m c stage degrees
        let O := (quaternionicResidualOrdinaryNormalizedData s m c).parameterFunctor χ
          (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket
        ∃ e : X ≅ O.obj U₀,
          (quaternionicNormalizedChamberFibre s m lam a).comp
              ((stage.inner.parameterEvaluation stage.coarse_bracket stage.zeroCharacter Z₀).comp
                (((quaternionicResidualOrdinaryNormalizedData s m c).parameterEvaluation
                  (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket χ U₀).comp
                    (Representations.linearMap e.hom))) =
            quaternionicFamilyEvaluation s m lam x p₀ a ∧
            stage.inner.parabolicData.parabolic.toSubmodule ⊔
              (quaternionicResidualOrdinaryLeviPair s m c).inclusion.range.toSubmodule = ⊤) →
    ∃ stage : QuaternionicOrdinaryCoarseStage s m c,
      ∃ χ : PairCharacter (quaternionicResidualOrdinaryNormalizedData s m c).parabolicData.parabolicPair,
        χ.value = 1 ∧
        let Z₀ := quaternionicResidualOrdinaryNormalizedCoefficient s m degrees 0
        let U₀ := quaternionicCoarseZeroInduction s m c stage degrees
        let O := (quaternionicResidualOrdinaryNormalizedData s m c).parameterFunctor χ
          (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket
        ∃ e : X ≅ O.obj U₀,
          (quaternionicNormalizedChamberFibre s m lam a).comp
              ((stage.inner.parameterEvaluation stage.coarse_bracket stage.zeroCharacter Z₀).comp
                (((quaternionicResidualOrdinaryNormalizedData s m c).parameterEvaluation
                  (originalQuaternionicSymplecticCartanPair (s + m) s).preservesBracket χ U₀).comp
                    (Representations.linearMap e.hom))) =
            quaternionicFamilyEvaluation s m lam x p₀ a ∧
            stage.inner.parabolicData.parabolic.toSubmodule ⊔
              (quaternionicResidualOrdinaryLeviPair s m c).inclusion.range.toSubmodule = ⊤ ∧
          ∀ {U : Representations.{0} (quaternionicResidualOrdinaryLeviPair s m c)}
            (j : U ⟶ U₀), U.IsIrreducible → (∃ p : U₀ ⟶ U, j ≫ p = 𝟙 U) →
                SectionThree.PositiveLanglandsImage
                  (originalQuaternionicCompactWeightData (s + m) s)
                  (O.map j ≫ e.inv ≫
                    F.operator p₀ a (quaternionicOppositeChamber s a) hlong) := by
  intro X degrees c hs
  refine hs.elim fun stage hstage ↦ ?_
  refine hstage.elim fun χ hχ ↦ ?_
  refine hχ.2.2.elim fun e he ↦ ?_
  refine ⟨stage, χ, hχ.1, e, he.1, he.2, ?_⟩
  intro U j hi hj
  exact hp p₀ a hpos.1 hpos.2 stage χ hχ.1 hχ.2.1 e he.1 hlong
    (U := U) j hi hj

end ClassicalFPP.SectionFive

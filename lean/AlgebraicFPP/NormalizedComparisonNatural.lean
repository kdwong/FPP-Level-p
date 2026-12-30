import ClassicalFPP.RightCoinductionCrossCoefficient
import ClassicalFPP.NormalizedCoinductionFiniteEvaluation
import AlgebraicFPP.LeftWeaklyGoodKernel

/-! Naturality of the normalized comparison in the inducing module. -/

noncomputable section

set_option quotPrecheck false

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ρ" X:arg => UniversalEnvelopingAlgebra.lift ℂ (Representations.action X)
local notation "j" Z:arg => compactLieInducedGenerator Q.oppositeParabolic
  ((Q.normalizedLevi Z).action.comp Q.oppositeLeviProjection)
local notation "F" => Q.normalizedOppositeToCoinduced
local notation "I" => Q.normalizedInductionFunctor
local notation "C" => Q.normalizedCoinductionFunctor
local notation "ε" => Q.normalizedCoinductionCounit

variable {Z W : Representations.{u} Q.leviPair}

set_option backward.isDefEq.respectTransparency false in
private theorem normalizedComparison_generator_naturality (f : Z ⟶ W) (v : Z.V) :
    linearMap (F W) ((j W) (linearMap f v)) =
      linearMap ((C).map f) (linearMap (F Z) ((j Z) v)) := by
  apply sub_eq_zero.mp
  apply Q.normalizedCoinduction_oppositeEvaluation_separates W
  intro u
  rw [map_sub, map_sub, sub_eq_zero]
  let a : U 𝔤 := TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.oppositeRadical.incl u
  let y := linearMap (F Z) ((j Z) v)
  have he := enveloping_action_natural (linearMap ((C).map f))
    (morphism_intertwines ((C).map f)).1 a y
  have hf := enveloping_action_natural (linearMap (Q.determinantMap f))
    (morphism_intertwines (Q.determinantMap f)).1 (Q.envelopingProjection a) v
  have hε : ε W ((ρ ((C).obj W)) a (linearMap ((C).map f) y)) =
      linearMap f (ε Z ((ρ ((C).obj Z)) a y)) :=
    (congrArg (ε W) he.symm).trans (LinearMap.congr_fun (Q.normalizedCoinductionFunctor_counit f) _)
  exact (Q.normalizedCoinductionCounit_act_generator W a (linearMap f v)).trans
    (hf.symm.trans ((congrArg (linearMap f)
      (Q.normalizedCoinductionCounit_act_generator Z a v).symm).trans hε.symm))

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary comparison commutes with every morphism of inducing
modules. There is no condition on the infinitesimal characters. -/
theorem normalizedOppositeToCoinduced_naturality (f : Z ⟶ W) :
    (I).map f ≫ F W = F Z ≫ (C).map f := by
  let A := Q.oppositeInflationFunctor
  let D := Q.determinantFunctor
  apply RationalInduction.pairInduced_hom_ext Q.oppositeParabolic Q.ambientPair Q.oppositePair
    (A.obj (D.obj Z)) Q.ambient_preservesBracket Q.oppositePair_adjoint Q.opposite_inclusion
    Q.ambient_adjoint_differential ((C).obj W)
  intro v
  have hj := RationalInduction.lieInduction_map_generator Q.oppositeParabolic Q.ambientPair
    Q.oppositePair Q.ambient_preservesBracket Q.oppositePair_adjoint Q.opposite_inclusion
    Q.ambient_adjoint_differential (A.map (D.map f)) v
  exact (congrArg (linearMap (F W)) hj).trans (Q.normalizedComparison_generator_naturality f v)

/-- The canonical transformation from opposite induction to coinduction. -/
def normalizedOrdinaryComparison : I ⟶ C where
  app := F
  naturality _ _ f := Q.normalizedOppositeToCoinduced_naturality f

/-- The comparison is invertible on each coefficient with weakly good
infinitesimal character. -/
theorem normalizedOrdinaryComparison_isIso (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (Z : Representations.{u} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam) :
    IsIso (Q.normalizedOrdinaryComparison.app Z) :=
  Q.normalizedOppositeToCoinduced_isIso_of_character Z hC lam hgood hχ

end ClassicalFPP.ProperThetaStableParabolic

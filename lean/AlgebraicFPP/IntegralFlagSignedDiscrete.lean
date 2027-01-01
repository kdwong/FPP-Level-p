import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagMultiplicityOne
import AlgebraicFPP.IntegralFlagEvaluatedDegree
import AlgebraicFPP.IntegralFlagPlaneType
import ClassicalFPP.SectionFourPlaneDiscreteSeriesTransition

/-! Normalization on the least type of a plane and a real line. -/
noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1280000
set_option maxRecDepth 3000
set_option Elab.async false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance degreeReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance degreeTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)


namespace SignedDiscrete

abbrev fibre (m k : ℕ) (hk : 2 ≤ k) :=
  planeSignedFibreRepresentation (planeDiscreteCompactAction k (lt_of_lt_of_le (by decide : 0 < 2) hk)) m

abbrev space (m k : ℕ) (hk : 2 ≤ k) := planeOriginalCompactInducedSpace (fibre m k hk)

abbrev compact (m k : ℕ) (hk : 2 ≤ k) :=
  planeOriginalSpecialOrthogonalInduction (fibre m k hk)


def Normalized (m k : ℕ) (hk : 2 ≤ k) (x t : ℂ) (A : Module.End ℂ (space m k hk)) : Prop :=
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  let ρ := planeDiscreteCompactAction k (by omega : 0 < k)
  let h := planeDiscreteUntwistedCompactCompatibility k (by omega : 0 < k)
  let ρₘ := planeSignedFibreRepresentation ρ m
  (∀ Y, A.comp
    (planeNormalizedMatrixAction ρₘ (planeUntwistedAction (D := planeDiscreteCarrier))
      (planeSignedFibre_compactCompatibility ρ
        (planeUntwistedAction (D := planeDiscreteCarrier)) m h) x t Y) =
    (planeOppositeNormalizedMatrixAction ρₘ
      (planeUntwistedAction (D := planeDiscreteCarrier))
      (planeSignedFibre_compactCompatibility ρ
        (planeUntwistedAction (D := planeDiscreteCarrier)) m h) x t Y).comp A) ∧
  (∀ T : (planeVk k).IntertwiningMap (compact m k hk), A.comp T.toLinearMap = T.toLinearMap)

variable {m k : ℕ} {hk : 2 ≤ k}
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  [Representation.IsIrreducible τ]

include hτ in
theorem degree (F : τ.IntertwiningMap (compact m k hk)) (hf : F ≠ 0) :
    ∃ l : ℕ, k ≤ l ∧ Module.finrank ℂ U = 2*l + 1 := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  let ρ := planeDiscreteCompactAction k (by omega : 0 < k)
  let h := planeDiscreteUntwistedCompactCompatibility k (by omega : 0 < k)
  let hs := planeSignedFibre_compactCompatibility ρ
    (planeUntwistedAction (D := planeDiscreteCarrier)) m h
  refine evaluated_degree τ hτ k (fibre m k hk) hs.isSmoothLocallyFinite ?_ F hf
  intro d
  have he := planeOriginalInducing_cartan (fibre m k hk) hs d
  change planeDiscreteLieAction k planeH d = _ at he
  rwa [planeDiscreteLieAction_H] at he

#print axioms degree
end SignedDiscrete
end ClassicalFPP.SectionFour.RealPlane

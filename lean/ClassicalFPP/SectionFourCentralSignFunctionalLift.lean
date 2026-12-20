import ClassicalFPP.SectionFourCentralSignInducedDetection
import ClassicalFPP.SectionFourCentralSignActionTensor

/-! The inducing functional as the difference of evaluated actions on a tensor. -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

open SectionFour

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "N" => J.data.outer
local notation "p" => J.data.outer.parabolicData.parabolic
local notation "νSpace" => Module.Dual ℂ G.splitSpace

/-- With one fixed compact inducing map, the difference of evaluated actions
on a tensor is scalar multiplication of the product of the split differential
and the inducing coefficient. The family of lifts is chosen before the
parameter and increment are quantified. -/
theorem outer_exists_matched_tensorAction
    (hA : AlgebraicPointsSeparate A) (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : PairModule.{u} J.leviPair)
    {U M : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M]
    (c : TauCeti.Comodule ℂ A U) (F : U →ₗ[ℂ] Z.V)
    (hF : F.rTensor O ∘ₗ (corestrictRationalComodule (N).parabolicData.compact.coordinate.toCoalgHom c).coact =
      Z.coact ∘ₗ F)
    (z : νSpace) (hz : ∀ Y : P.k, z (J.splitProjection Y.val) = 0)
    (i : M →ₗ[ℂ] (ℂ ⊗[ℝ] g₀)) (ℓ : Module.Dual ℂ Z.V) :
    let X (ν : νSpace) := J.data.ordinaryFrom Z ν
    let e (ν : νSpace) := (N).parameterEvaluation P.preservesBracket (J.data.outerSplit.character ν) Z
    ∃ f : ∀ ν : νSpace, U →ₗ[ℂ] (X ν).V,
      (∀ ν, (f ν).rTensor A ∘ₗ c.coact = (X ν).coact ∘ₗ f ν ∧ (e ν).comp (f ν) = F) ∧
      ∀ (ν : νSpace) (v : ℂ),
        let ν' := ν + v • z
        ordinaryEvaluatedLieAction i (e ν') (X ν').action.toLinearMap ℓ (f ν') -
            ordinaryEvaluatedLieAction i (e ν) (X ν).action.toLinearMap ℓ (f ν) =
          v • TensorProduct.dualDistrib ℂ M U
            ((z.comp (J.splitProjection.comp i)) ⊗ₜ[ℂ] (ℓ.comp F)) := by
  intro X e
  obtain ⟨f, hf, ha⟩ := J.outer_exists_matched_compactAction hA hspan Z c F hF z hz
  refine ⟨f, hf, ?_⟩
  intro ν v ν'
  exact ordinaryEvaluatedLieAction_sub_of_apply i (e ν) (e ν') (X ν).action.toLinearMap
    (X ν').action.toLinearMap (f ν) (f ν') ℓ (z.comp (J.splitProjection.comp i)) F v
    (fun Y x ↦ ha ν v (i Y) x)

/-- The tensor has nonzero evaluated action difference for every nonzero
increment along the split direction, using one family of compact lifts
with the prescribed inducing evaluation. -/
def DetectsByMatchedTensorAction
    (Z : PairModule.{u} J.leviPair)
    {U M : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M]
    (c : TauCeti.Comodule ℂ A U) (F : U →ₗ[ℂ] Z.V) (z : νSpace)
    (i : M →ₗ[ℂ] (ℂ ⊗[ℝ] g₀)) (ℓ : Module.Dual ℂ Z.V) (x : M ⊗[ℂ] U) : Prop :=
    let X (ν : νSpace) := J.data.ordinaryFrom Z ν
    let e (ν : νSpace) := (N).parameterEvaluation P.preservesBracket (J.data.outerSplit.character ν) Z
    ∃ f : ∀ ν : νSpace, U →ₗ[ℂ] (X ν).V,
      (∀ ν, (f ν).rTensor A ∘ₗ c.coact = (X ν).coact ∘ₗ f ν ∧ (e ν).comp (f ν) = F) ∧
      ∀ (ν : νSpace) (v : ℂ), v ≠ 0 →
        let ν' := ν + v • z
        (ordinaryEvaluatedLieAction i (e ν') (X ν').action.toLinearMap ℓ (f ν') -
          ordinaryEvaluatedLieAction i (e ν) (X ν).action.toLinearMap ℓ (f ν)) x ≠ 0

/-- Nonvanishing of the product functional implies detection by the
difference of the actual evaluated actions. -/
theorem detectsByMatchedTensorAction_of_nonzero
    (hA : AlgebraicPointsSeparate A) (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : PairModule.{u} J.leviPair)
    {U M : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M]
    (c : TauCeti.Comodule ℂ A U) (F : U →ₗ[ℂ] Z.V)
    (hF : F.rTensor O ∘ₗ (corestrictRationalComodule (N).parabolicData.compact.coordinate.toCoalgHom c).coact =
      Z.coact ∘ₗ F)
    (z : νSpace) (hz : ∀ Y : P.k, z (J.splitProjection Y.val) = 0)
    (i : M →ₗ[ℂ] (ℂ ⊗[ℝ] g₀)) (ℓ : Module.Dual ℂ Z.V) (x : M ⊗[ℂ] U)
    (hx : TensorProduct.dualDistrib ℂ M U ((z.comp (J.splitProjection.comp i)) ⊗ₜ[ℂ] (ℓ.comp F)) x ≠ 0) :
    J.DetectsByMatchedTensorAction Z c F z i ℓ x := by
  unfold DetectsByMatchedTensorAction
  obtain ⟨f, hf, ha⟩ := J.outer_exists_matched_tensorAction hA hspan Z c F hF z hz i ℓ
  refine ⟨f, hf, ?_⟩
  intro ν v hv ν'
  rw [ha ν v]
  exact mul_ne_zero hv hx

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

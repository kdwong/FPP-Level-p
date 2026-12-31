import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTensorGrouping
import AlgebraicFPP.PlaneAmbientRestriction
import AlgebraicFPP.PlaneTensorPullback
import AlgebraicFPP.PlaneTensorShift

/-! Evaluation of induced tensors with equal determinant on the two factors. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace ParityTensor
open ClassicalFPP.SectionSeven.Orientation
variable {D E x y : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing x] [LieAlgebra ℂ x] [LieRing y] [LieAlgebra ℂ y]
    {L : GKCoordinates D x} [hL : L.Presentation] {Q : GKCoordinates E y} [hQ : Q.Presentation]
    (N : NormalizedData P M) (F : NormalizedData Q L)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hc : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (Z : Representations.{0} M) (X : Representations.{0} L)
    (hN : N.MeetsCompact) (hF : F.MeetsCompact)
    {W I l : Type} [AddCommGroup W] [Module ℂ W] [Group I] [LieRing l] [LieAlgebra ℂ l]
    {K H C J : Type} [Group K] [Group H] [Group C] [Group J]
    (κ : K →* WithConv (B →ₐ[ℂ] ℂ))
    (hk : SeparatingPointFamily fun a ↦ (κ a).ofConv)
    (η : H →* WithConv (A →ₐ[ℂ] ℂ))
    (hη : SeparatingPointFamily fun a ↦ (η a).ofConv)
    (u : C →* WithConv (D →ₐ[ℂ] ℂ))
    (hu : SeparatingPointFamily fun a ↦ (u a).ofConv)
    (v : J →* WithConv (E →ₐ[ℂ] ℂ))
    (hv : SeparatingPointFamily fun a ↦ (v a).ofConv)
    (β : Representation ℂ I W) (ω : l →ₗ⁅ℂ⁆ End ℂ W)
    {φ : K →* ℤˣ} {ψ : H →* ℤˣ} {θ : I →* ℤˣ}
    (j : K →* H) (hj : ∀ k, (η (j k)).ofConv =
      (κ k).ofConv.comp N.parabolicData.compact.coordinate.toAlgHom)
    (a : C →* J) (ha : ∀ k, (v (a k)).ofConv =
      (u k).ofConv.comp F.parabolicData.compact.coordinate.toAlgHom)
    (p : J →* H) (q : J →* I) (d : H → J)
    (hd : ∀ h, ψ h = 1 → p (d h) = h ∧ q (d h) = 1)
    (i : X.V →ₗ[ℂ] Z.V ⊗[ℂ] W) (hi : Function.Injective i)

local notation "S" => (N.parameterFunctor (zeroTwist N) hb).obj Z
local notation "Y" => (F.parameterFunctor (zeroTwist F) hc).obj X
local notation "ev" => N.parameterEvaluation hb (zeroTwist N) Z
local notation "ev₀" => F.parameterEvaluation hc (zeroTwist F) X
local notation "ρ" => (pointRepresentation Z.coaction).comp κ
local notation "σ" => (pointRepresentation (S).coaction).comp η
local notation "τ" => (pointRepresentation (Y).coaction).comp v

include hN hF hη hv hj ha hi hd in
theorem square_of_stages
    (pull : ∀ z k, p z = j k → ∃ c, a c = z ∧
      ∀ x, i (atPoint (u c).ofConv X.coaction x) = TensorProduct.map ((ρ) k) (β (q z)) (i x)) :
    CompactSquare j (ρ) (σ) (ev) ψ p q d β (τ) (i.comp (ev₀)) := by
  refine ⟨fun h hh ↦ (hd h hh).1,fun h hh ↦ (hd h hh).2,
    evaluation_on_points N hb (zeroTwist N) Z rfl κ η j hj,
    N.parameterEvaluation_separating_compact_translates hb Z hN.1 η hη (zeroTwist N),?_,?_⟩
  · intro z k hz y
    obtain ⟨c,rfl,he⟩ := pull z k hz
    rw [LinearMap.comp_apply,LinearMap.comp_apply,
      evaluation_on_points F hc (zeroTwist F) X rfl u v a ha]
    exact he _
  intro y hy
  apply F.parameterEvaluation_separating_compact_translates hc X hF.1 v hv (zeroTwist F)
  intro z
  exact hi ((hy z).trans (map_zero i).symm)

local notation "DN" => N.parabolicData
local notation "DF" => F.parabolicData

theorem tensor_stage_action (U : TensorFrame Q v p q (σ) (S).action β ω)
    (π : (DF).parabolic →ₗ⁅ℂ⁆ (DN).parabolic)
    (hp : ∀ z : (DF).parabolic, (U.lie z.val).1 = (π z).val)
    (hr : ∀ z : (DF).parabolic, F.halfDensity.differential z = N.halfDensity.differential (π z))
    (ht : ∀ (z : (DF).parabolic) w, i (X.action ((DF).projection z) w) =
      (Z.action ((DN).projection (π z))).rTensor W (i w) +
        (ω (U.lie z.val).2).lTensor Z.V (i w)) :
    ∀ z : (DF).parabolic, ∃ b : End ℂ (Z.V ⊗[ℂ] W),
      (∀ x, (i.comp (ev₀)) ((Y).action z.val x) = b ((i.comp (ev₀)) x)) ∧
      ∀ y, (ev).rTensor W (U.equiv (U.pair.action z.val y)) =
        b ((ev).rTensor W (U.equiv y)) := by
  intro z
  refine ⟨shiftAction (Z.action ((DN).projection (π z))) (ω (U.lie z.val).2)
    (N.halfDensity.differential (π z) + (zeroTwist N).differential (π z)),?_,?_⟩
  · intro x
    rw [LinearMap.comp_apply,F.parameterEvaluation_action,LinearMap.comp_apply,map_add,
      map_smul,ht,hr,shift_apply]
    rfl
  intro y
  rw [U.action,hp]
  exact shift_evaluation _ _ _ _ _ (N.parameterEvaluation_action hb (zeroTwist N) Z (π z)) _

#print axioms square_of_stages
#print axioms tensor_stage_action
end ParityTensor
end ClassicalFPP.SectionSeven

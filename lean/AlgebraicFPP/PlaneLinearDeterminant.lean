import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEvaluationLift
import AlgebraicFPP.PlaneDiscreteOrientation
import AlgebraicFPP.PlaneGroupedCoefficient
import ClassicalFPP.FiniteOrderPairCharacters

/-! The sign on the full linear group and on its plane Levi. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]

open ParityTensor SectionFour.RealPlane HopfAlgebra

namespace Orientation
variable (N : NormalizedData P M)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    {Z : Representations.{0} M}
    {n : ℕ} {k : Fin n → ℕ} {p : Fin n → m →ₗ⁅ℂ⁆ planeLie}
    {c : Fin n → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
    {χ : GroupLike ℂ B} (R : DiscretePlaneTensorRealization Z k p c χ)
    (w : GroupLike ℂ A) (hw : w.val ^ 2 = 1)
    (hc : N.parabolicData.compact.coordinate w.val = ∏ i, c i planeOrthogonalGenericMatrix.det)
local notation "S" => (N.parameterFunctor (zeroTwist N) hb).obj Z
local notation "ev" => N.parameterEvaluation hb (zeroTwist N) Z

include hw hc in
theorem determinant (hk : ∀ i, 0 < k i) :
    ∃ U : End ℂ (S).V, Signed (S) (fun a ↦ a w.val) U ∧
      Preserves U (discreteInvolution R) (ev) := by
  have h : (fun q : B →ₐ[ℂ] ℂ ↦ q (N.parabolicData.compact.coordinate w.val)) = detProduct c := by
    funext q
    rw [hc,map_prod]
    rfl
  have ht := discrete_signed R hk
  rw [← h] at ht
  have hp (a : A →ₐ[ℂ] ℂ) : a w.val * a w.val = 1 := by
    rw [← map_mul,← pow_two,hw,map_one]
  obtain ⟨U,hU,e⟩ := normalized N hb Z (zeroTwist N) rfl (squareOnePairCharacter P w hw)
    (fun _ ↦ rfl) hp ht
  exact ⟨U,hU,fun v ↦ (e v).symm⟩

variable {K : Type} [Group K] {ψ : K →* ℤˣ}
    {X : Representations.{0} P} {U : End ℂ X.V} {a : (A →ₐ[ℂ] ℂ) → ℂ}

def Signed.linear (h : Signed X a U) (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (he : ∀ k, a (κ k).ofConv = signValue (ψ k)) : LinearBlocks where
  V := X.V
  K := K
  m := g
  χ := ψ
  ρ := (pointRepresentation X.coaction).comp κ
  d := X.action
  T := h.atCompact κ he

#print axioms determinant
end Orientation
end ClassicalFPP.SectionSeven

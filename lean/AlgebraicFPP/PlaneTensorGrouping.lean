import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLinearDeterminant
import AlgebraicFPP.PlanePairedActions

/-! Simultaneous grouping of all strictly positive exponents with a common
component condition and a possibly noncompact residual representation. -/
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
variable {K H : Type} [Group K] [Group H]
    (κ : K →* WithConv (B →ₐ[ℂ] ℂ))
    (hk : SeparatingPointFamily fun a ↦ (κ a).ofConv)
    (η : H →* WithConv (A →ₐ[ℂ] ℂ))
    (hη : SeparatingPointFamily fun a ↦ (η a).ofConv)
    {φ : K →* ℤˣ} {ψ : H →* ℤˣ}
    (ha : ∀ a, detProduct c (κ a).ofConv = signValue (φ a))
    (hb' : ∀ b, (η b).ofConv w.val = signValue (ψ b))
    {r : K} {s : H} (ra : Reflection φ r) (rb : Reflection ψ s)
variable {D E x y : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing x] [LieAlgebra ℂ x] [LieRing y] [LieAlgebra ℂ y]
    {L : GKCoordinates D x} [L.Presentation] {Q : GKCoordinates E y} [Q.Presentation]
    {X : Representations.{0} L} {Y : Representations.{0} Q}
    {C J : Type} [Group C] [Group J]
    (u : C →* WithConv (D →ₐ[ℂ] ℂ))
    (hu : SeparatingPointFamily fun a ↦ (u a).ofConv)
    (v : J →* WithConv (E →ₐ[ℂ] ℂ))
    (hv : SeparatingPointFamily fun a ↦ (v a).ofConv)
    {W I l : Type} [AddCommGroup W] [Module ℂ W] [Group I] [LieRing l] [LieAlgebra ℂ l]
    (θ : I →* ℤˣ) (β : Representation ℂ I W) (ω : l →ₗ⁅ℂ⁆ End ℂ W)

include R hw hc hk hη ha hb' ra rb hu hv

/-- The zero-parameter induction in the full linear group is taken
before restricting to pairs of equal determinant. The two equations
of compact and infinitesimal tensor actions permit arbitrary compact
components in the residual factor. -/
theorem grouping (hpos : ∀ i, 0 < k i)
    (hz : Z.IsIrreducible) (hf : FiniteTypeMultiplicities Z.coaction)
    (hp : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hs : Function.Surjective N.parabolicData.projection)
    (h0 : ((N.functor hb).obj Z).IsIrreducible)
    (i : X.V →ₗ[ℂ] Z.V ⊗[ℂ] W) (hi : Function.Injective i)
    (f : Y.V →ₗ[ℂ] (S).V ⊗[ℂ] W) (hfi : Function.Injective f)
    (hi' : Paired i ((pointRepresentation X.coaction).comp u) X.action φ
      ((pointRepresentation Z.coaction).comp κ) Z.action θ β ω)
    (hf' : Paired f ((pointRepresentation Y.coaction).comp v) Y.action ψ
      ((pointRepresentation (S).coaction).comp η) (S).action θ β ω)
    (e : Y.V →ₗ[ℂ] X.V) (he : ∃ y, e y ≠ 0)
    (evs : ∀ z, (ev).rTensor W (f z) = i (e z)) :
    ∃ G : Grouping X Y, Full G.small.T G.small.d ∧ Full G.large.T G.large.d := by
  obtain ⟨U,hU,hpar⟩ := determinant N hb R w hw hc hpos
  have hT := discrete_signed R hpos
  have hS := irreducible_pullback_iso (zeroIso N hb Z) h0
  have hfin := admissible N hb Z (zeroTwist N) rfl hp hf
  let G : Grouping X Y :=
    { small := hT.linear κ ha
      large := hU.linear η hb'
      W := W
      Γ := residual θ β ω
      C := C
      H := J
      κ := u
      hk := hu
      η := v
      hη := hv
      i := i
      f := f
      hi := hi
      hf := hfi
      lifts := hi'.lifts
      descends := hi'.descends
      lifts' := hf'.lifts
      e := ev
      parity := hpar
      compact := fun k ↦ compact_lift N hb Z (zeroTwist N) rfl (κ k).ofConv
      lie := lie_lift N hb Z (zeroTwist N) hs
      evaluation := e
      nonzero := he
      evaluates := evs }
  exact ⟨G,hT.full κ hk ha hz hf ra,hU.full η hη hb' hS hfin rb⟩

#print axioms grouping
end Orientation
end ClassicalFPP.SectionSeven

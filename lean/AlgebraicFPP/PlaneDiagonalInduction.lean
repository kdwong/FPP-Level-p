import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDiagonalSimple
import AlgebraicFPP.PlaneTensorGrouping
import AlgebraicFPP.PlaneCartanCover

/-! Lemma 7.5 with arbitrary residual action on the small coefficient. -/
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
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace ParityTensor
open PlaneCartan
open ClassicalFPP.SectionSeven.Orientation SectionFour.RealPlane HopfAlgebra
variable {D E x y : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing x] [LieAlgebra ℂ x] [LieRing y] [LieAlgebra ℂ y]
    {L : GKCoordinates D x} [hL : L.Presentation] {Q : GKCoordinates E y} [hQ : Q.Presentation]
    (N : NormalizedData P M) (F : NormalizedData Q L)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hc : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (Z : Representations.{0} M) (X : Representations.{0} L)
    (hN : N.MeetsCompact) (hF : F.MeetsCompact)
    {φ : WithConv (B →ₐ[ℂ] ℂ) →* ℤˣ}
    {ψ : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) →* ℤˣ}
    (D₀ : DiagonalStage N F φ ψ) (U₀ : D₀.Coefficient Z X)
    {r : WithConv (B →ₐ[ℂ] ℂ)} (R : Reflection φ r)
    (hsN : Function.Surjective N.parabolicData.compact.coordinate)
    (hsF : Function.Surjective F.parabolicData.compact.coordinate)
    (hs : Function.Surjective F.parabolicData.projection)

local notation "H₀" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
local notation "K₀" => WithConv (B →ₐ[ℂ] ℂ)
local notation "Y₀" => (F.parameterFunctor (zeroTwist F) hc).obj X

variable {n : ℕ} {k : Fin n → ℕ} {pr : Fin n → m →ₗ⁅ℂ⁆ planeLie}
    {c : Fin n → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
    {χ : GroupLike ℂ B} (R₀ : DiscretePlaneTensorRealization Z k pr c χ)
    (det : GroupLike ℂ (ℂ ⊗[ℝ] A)) (det2 : det.val ^ 2 = 1)
    (detκ : ∀ a : WithConv (B →ₐ[ℂ] ℂ), detProduct c a.ofConv = signValue (φ a))
    (detη : ∀ a : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ), a.ofConv det.val = signValue (ψ a))
    (detm : N.parabolicData.compact.coordinate det.val = ∏ i, c i planeOrthogonalGenericMatrix.det)
    (hpos : ∀ i, 2 ≤ k i)
    (hz : Z.IsIrreducible) (hf : FiniteTypeMultiplicities Z.coaction)
    {δ : Type} (blocks : Fin n → δ)
    (classification : DiscreteParameter blocks (angular k) →
      QuotientAndLowest ((N.functor hb).obj Z))
    (finite : FiniteDimensional ℂ ((N.functor hb).obj Z ⟶ (N.functor hb).obj Z))
    (splitOff : ∀ {T : Representations.{0} P} (e : T ⟶ (N.functor hb).obj Z),
      Function.Injective (linearMap e) → ∃ p : (N.functor hb).obj Z ⟶ T, e ≫ p = 𝟙 T)
    (hX : X.IsIrreducible)

include hN hF U₀ R hsN hsF hs R₀ det2 detκ detη detm hpos hz hf classification finite splitOff hX

theorem diagonal_induction : (Y₀).IsIrreducible := by
  have hp (i) : 0 < k i := Nat.lt_of_lt_of_le (by decide : 0 < 2) (hpos i)
  have h0 := (classification (of_regular (regular_angular blocks k hpos))).simple
    hP.linearReductivity finite splitOff
  obtain ⟨U,hU,he⟩ := determinant N hb R₀ det det2 detm hp
  have hT := discrete_signed R₀ hp
  have hS := irreducible_pullback_iso (zeroIso N hb Z) h0
  have hfin := admissible N hb Z (zeroTwist N) rfl hN.1 hf
  have Rs : Reflection ψ ((pointPullback N.parabolicData.compact.coordinate) r) :=
    ⟨by rw [←map_mul,R.square,map_one],(D₀.sign r).trans R.sign⟩
  have h₁ := hT.full (MonoidHom.id (K₀))
    (fun a b hab ↦ hM.separates a b (fun p ↦ hab (WithConv.toConv p))) detκ hz hf R
  have h₂ := hU.full (MonoidHom.id (H₀))
    (fun a b hab ↦ hP.separates a b (fun p ↦ hab (WithConv.toConv p))) detη hS hfin Rs
  exact D₀.simple hb hc Z X hN hF U₀ R _ _ he h₁.both h₂ det.val detη hsN hsF hs hX

#print axioms diagonal_induction
end ParityTensor
end ClassicalFPP.SectionSeven

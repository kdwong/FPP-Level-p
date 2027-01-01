import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagProjected
import AlgebraicFPP.IntegralFlagQuotientOperator
import AlgebraicFPP.IntegralFlagImage
import AlgebraicFPP.SpinCompactFinite
import AlgebraicFPP.OrientedSelectedOperator

/-! The ordered long image and its compact multiplicities, including singular parameters. -/
noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionSeven
open Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]

open SectionFour SignedOrder Representations

open SignedOrder
variable {R : IntegralDatum} {I : Finset (Fin R.f)}
    (K : ABPTV.CompactRealization A)
    (α : Representation ℂ K.K R.LargeSpace) (ρ : Representation ℂ K.K R.SmallSpace)
    (allowed : CompactType A → Prop) (U : CompactType A)
local notation "par" => SignedOrder.line R.exponents (R.movingBlocks I)
local notation "cpt" => K.complexPoints

variable {E : Type} [AddCommGroup E] [Module ℂ E]
    {S : Ray → Grade R.blockNumber → Representations.{0} P.pairCoordinates}
    {ev : ∀ t a, (S t a).V →ₗ[ℂ] E}
    (V : CompactIdentifications (S := S) ev)
    (hf : ∀ a, FiniteTypeMultiplicities (S origin a).coaction)
    (B : AlgebraicKnappSteinFamily S)
    (reg : ∀ t u v, Forward (SignedOrder.line R.exponents (R.movingBlocks I) t) u v → B.regular t u v)
local notation "D" τ:arg => V.coordinates (κ := cpt) (δ := typeAt (cpt) τ)
  (fun a ↦ finite_at_compact_points K _ (hf a) τ)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

theorem quotient_image
    (W : CompactWeightData P) (a : Grade R.blockNumber)
    (hs : Refines a R.exponents (R.movingBlocks I))
    (hE : ∀ t, SectionFive.CompactEvaluationDetermines (S t a) (ev t a))
    {J : Representations.{0} P.pairCoordinates} (q₀ : S origin a ⟶ J)
    (hq₀ : Function.Surjective (linearMap q₀)) (hJ : J.IsIrreducible)
    (hl : W.IsLowest J.coaction U)
    (N : TemperedStage (P := P) (fun t ↦ S t a) (fun t ↦ ev t a))
    (hpos : ∀ (Y : Representations.{0} N.M) (i : Y ⟶ N.Z) (q : N.Z ⟶ Y),
      Y.IsIrreducible → i ≫ q = 𝟙 Y →
      ∀ t,
        SectionThree.PositiveLanglandsImage W (N.inclusion i t ≫ B.operator t a
          (SignedOrder.opposite a) (reg t _ _ (hs.forward _ t.property _))))
    (h : B.CompactInvariantOfCrossedParameters (fun u ↦ w u.val) (fun t ↦ w (par t)) ev)
    (hw : ∀ τ, allowed τ → WallActions (I := I) α ρ (typeAt (cpt) τ)
      ((D τ).operators (e := par) B reg)) :
    FixedImage (P := P) K α ρ allowed U I (fun t ↦ S t a) := by
  let y := SignedOrder.opposite a
  let L (t : Ray) := B.operator t a y (reg t a y (hs.forward _ t.property _))
  obtain ⟨π,hπ,hir,hn⟩ := N.quotient_operator K W L hE q₀ hq₀ hJ hl hpos
    (fun t ↦ V.j t a) (fun t ↦ V.bijective t a) (fun t ↦ V.preserves t a)
  refine ⟨fun t ↦ S t y,fun t ↦ π t ≫ L t,hir,hn,(S origin y).V,inferInstance,inferInstance,
    compactAt (cpt) (S origin y),fun t ↦ (V.toOrigin (cpt) t a).symm,fun t ↦ V.toOrigin (cpt) t y,?_⟩
  intro τ hτ
  exact V.ordered_at (κ := K.complexPoints) (δ := typeAt (cpt) τ)
    (fun b ↦ finite_at_compact_points K _ (hf b) τ) B reg hs π hπ h (hw τ hτ)

#print axioms quotient_image
end ClassicalFPP.SectionSix.IntegralDatum

import AlgebraicFPP.SpinInitialProjection
import AlgebraicFPP.SignaturePositiveSeries
/-! Positive image on the selected summand of the tempered induction. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

section
open SectionSeven.Axes SectionSeven.SignedOrder CategoryTheory

variable {A₀ g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g} [P.pairCoordinates.Presentation] {c d : ℕ}
  (K : ABPTV.CompactRealization A₀) {x y : Fin c → ℝ} {I : Finset (Fin c)}
  {μ : CompactType A₀} {allowed : CompactType A₀ → Prop}
  {S : Ray → Representations.{0} P.pairCoordinates}
  (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀))
  {E : Type} [AddCommGroup E] [Module ℂ E] (V : Grade c → OrdinaryVariation P E)
local notation "M" => (fun (t : Ray) (a : Grade c) ↦ (V a).member t)
local notation "ev" => (fun (t : Ray) (a : Grade c) ↦ (V a).evaluate t)
local notation "ω" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- An initial fine principal series, a compatible realization by stages,
and the ordinary normalized operators suffice. Only a single refinement
is used. No projected operator is assumed. -/
theorem selected_series_of_circles
    (hm : LineMotion d x I) (hy : ∀ i, 0 < y i) (hi : Function.Injective y)
    (ho : ∀ i j, x i < x j → y i < y j)
    (hd₁ : ∀ τ, allowed τ → LineDecomposition U τ)
    (hd₂ : ∀ τ, allowed τ → EndDecomposition U τ)
    (hr : ∀ (τ : CompactType A₀) p q, ∃ p' q',
      angularGenerator U τ.action p' q' = -angularGenerator U τ.action p q)
    (hf : ∀ a, Function.Injective (V a).fibre)
    (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t a b, Forward (SignedOrder.line x I t) a b → B.regular t a b)
    (hcross : B.CompactInvariantOfCrossedParameters (fun a ↦ ω a.val)
      (fun t ↦ ω (SignedOrder.line x I t)) ev)
    (hw : OrdinaryVariation.OnLowestCircles V U (e := SignedOrder.line x I) B reg)
    (D : CompactWeightData P)
    (hl : D.IsLowest (M origin (initial hy hi)).coaction μ)
    (L : TemperedStage (P := P) (fun t ↦ M t (initial hy hi)) (fun t ↦ ev t (initial hy hi)))
    (hpos : ∀ (U : Representations.{0} L.M) (i : U ⟶ L.Z) (p : L.Z ⟶ U),
      U.IsIrreducible → i ≫ p = 𝟙 U →
      D.IsLowest ((L.inductionAt origin).obj U).coaction μ → ∀ t,
        SectionThree.PositiveLanglandsImage D
          (L.inclusion i t ≫ B.operator t (initial hy hi) (SignedOrder.opposite (initial hy hi))
            (reg t _ _ ((initial_refines hm hy hi ho).forward _ t.property _))))
    (hsub : ∀ t, Representations.IsSubquotient (M t (initial hy hi)) (S t)) :
    SpinPositiveSeries (P := P) K U x y I μ allowed S := by
  obtain ⟨π,hπ,himg⟩ := spin_projection_at_initial (P := P) (x := x) (y := y) (I := I)
    (μ := μ) («M» := M) («ev» := ev) D (OrdinaryVariation.identifications V) B reg
    (initial hy hi) rfl (initial_refines hm hy hi ho)
    (fun t ↦ (V (initial hy hi)).evaluation_determines (hf (initial hy hi)) t) hl hsub L hpos
  refine SpinPositiveSeries.of_variations K U V B reg hcross π hπ himg ?_
  intro τ hτ
  exact OrdinaryVariation.on_walls V K U τ (e := SignedOrder.line x I)
    hf (hd₁ τ hτ) (hd₂ τ hτ) (hr τ) B reg
    (OrdinaryVariation.values_of_lowest_circles V U K τ (e := SignedOrder.line x I) B reg hw) _
end
end ClassicalFPP.SectionSix

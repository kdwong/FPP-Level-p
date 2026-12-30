import AlgebraicFPP.SpinTemperedFace
import AlgebraicFPP.SignatureLineBasis
import AlgebraicFPP.SignatureAngularReverse
import AlgebraicFPP.SpinVariationSeries
import AlgebraicFPP.SpinMinimalWalls

/-! Spin series on the two rows of the real signature group. -/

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

private theorem positive_series_of_circles
    (hl : ∀ τ, allowed τ → LineDecomposition U τ)
    (he : ∀ τ, allowed τ → EndDecomposition U τ)
    (hr : ∀ (τ : CompactType A₀) p q, ∃ p' q',
      angularGenerator U τ.action p' q' = -angularGenerator U τ.action p q)
    (hf : ∀ a, Function.Injective (V a).fibre)
    (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t a b, Forward (SignedOrder.line x I t) a b → B.regular t a b)
    (hcross : B.CompactInvariantOfCrossedParameters (fun a ↦ ω a.val)
      (fun t ↦ ω (SignedOrder.line x I t)) ev)
    (D : CompactWeightData P)
    (hs : ∀ a : Grade c, a.val = y →
      D.IsLowest (M origin a).coaction μ ∧
      (∀ t, Representations.IsSubquotient (M t a) (S t)) ∧
      ∃ N : TemperedStage (P := P) (fun t ↦ M t a) (fun t ↦ ev t a),
        ∀ (U : Representations.{0} N.M) (i : U ⟶ N.Z) (p : N.Z ⟶ U),
          U.IsIrreducible → i ≫ p = 𝟙 U → ∀ (r : Refines a x I) (t : Ray),
            SectionThree.PositiveLanglandsImage D
              (N.inclusion i t ≫ B.operator t a (SignedOrder.opposite a)
                (reg t a (SignedOrder.opposite a) (r.forward _ t.property _))))
    (hw : OrdinaryVariation.OnLowestCircles V U (e := SignedOrder.line x I) B reg) :
    SpinPositiveSeries (P := P) K U x y I μ allowed S := by
  have hπ := exists_selected_spin_projection (P := P) (x := x) (y := y) (I := I)
    (μ := μ) (S := S) («M» := M) («ev» := ev) D (OrdinaryVariation.identifications V) B reg
    (fun a t ↦ (V a).evaluation_determines (hf a) t) hs
  apply hπ.elim
  intro π hp
  refine SpinPositiveSeries.of_variations K U V B reg hcross π hp.1 hp.2 ?_
  intro τ hτ
  exact OrdinaryVariation.on_walls V K U τ (e := SignedOrder.line x I)
    hf (hl τ hτ) (he τ hτ) (hr τ) B reg
    (OrdinaryVariation.values_of_lowest_circles V U K τ (e := SignedOrder.line x I) B reg hw) _
end

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))

open SectionSeven.Axes
variable {c d : ℕ}
variable (f : RealFrame (CompactRowIndex (Fin ε) (Fin a))
    (CompactRowIndex (Fin δ) (Fin b)) (c+d) c)
local notation "D₀" => signaturePlane P hθ f
open SectionSeven.SignedOrder CategoryTheory
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] [P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A₀) {x y : Fin c → ℝ} {I : Finset (Fin c)}
  {μ : CompactType A₀} {allowed : CompactType A₀ → Prop}
  {S : Ray → Representations.{0} P.pairCoordinates}

local notation "ω" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable {E : Type} [AddCommGroup E] [Module ℂ E]
    (V : Grade c → OrdinaryVariation P E)
local notation "M" => (fun (t : Ray) (a : Grade c) ↦ (V a).member t)
local notation "ev" => (fun (t : Ray) (a : Grade c) ↦ (V a).evaluate t)

/-- On the actual detecting tensor, normalization on the lowest circle
weights suffices. The transition on weights two and minus two follows
from the two parabolic evaluations, including at parameter one. -/
theorem signature_positive_series (h : SpinLinePlanes P hθ f μ allowed)
    (hf : ∀ a, Function.Injective (V a).fibre)
    (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t a b, Forward (SignedOrder.line x I t) a b → B.regular t a b)
    (hcross : B.CompactInvariantOfCrossedParameters (fun a ↦ ω a.val)
      (fun t ↦ ω (SignedOrder.line x I t)) ev)
    (D : CompactWeightData P)
    (hs : ∀ a : Grade c, a.val = y →
      D.IsLowest (M origin a).coaction μ ∧
      (∀ t, Representations.IsSubquotient (M t a) (S t)) ∧
      ∃ N : TemperedStage (P := P) (fun t ↦ M t a) (fun t ↦ ev t a),
        ∀ (U : Representations.{0} N.M) (i : U ⟶ N.Z) (p : N.Z ⟶ U),
          U.IsIrreducible → i ≫ p = 𝟙 U → ∀ (r : Refines a x I) (t : Ray),
            SectionThree.PositiveLanglandsImage D
              (N.inclusion i t ≫ B.operator t a (SignedOrder.opposite a)
                (reg t a (SignedOrder.opposite a) (r.forward _ t.property _))))
    (hw : OrdinaryVariation.OnLowestCircles V (D₀) (e := SignedOrder.line x I) B reg) :
    SpinPositiveSeries (P := P) K (D₀) x y I μ allowed S := by
  exact positive_series_of_circles (P := P) (x := x) (y := y) (I := I)
    (μ := μ) (allowed := allowed) (S := S) K (D₀) V
    (signature_line_decomposition P hθ f h) (signature_end_decomposition P hθ f h)
    (signature_angular_reverse P hθ f) hf B reg hcross D hs hw

end ClassicalFPP.SectionSix

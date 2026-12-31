import AlgebraicFPP.SelectedSpinCircles
import AlgebraicFPP.SignatureProjectedImages

/-! The projected genuine images in the principal series of §7.1. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))

open SectionSeven.Axes
variable {c d : ℕ}
open CliffordAlgebra SpinClifford SectionSeven.Axes.RealFrame LieModule
variable [ρP : P.pairCoordinates.Presentation] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (K : ABPTV.CompactRealization A₀)
  (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (c+d) c)
  {y : Fin c → ℝ}
open OrdinaryGrading CategoryTheory
local notation "U₀" => signaturePlane P hθ f

open SignedOrder
variable {x : Fin c → ℝ} {I : Finset (Fin c)} {μ : CompactType A₀}
  {allowed : CompactType A₀ → Prop}
local notation "ω" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable {E : Type} [AddCommGroup E] [Module ℂ E]
    (V : Grade c → OrdinaryVariation P E)
local notation "M" => (fun (t : Ray) (a : Grade c) ↦ (V a).member t)
local notation "ev" => (fun (t : Ray) (a : Grade c) ↦ (V a).evaluate t)

variable {S : Ray → Representations.{0} P.pairCoordinates}

/-- An initial fine principal series, a compatible realization by stages,
and the ordinary normalized operators suffice. Only a single refinement
is used. No projected operator is assumed. -/
theorem signature_selected_series
    (hm : LineMotion d x I) (hy : ∀ i, 0 < y i) (hi : Function.Injective y)
    (ho : ∀ i j, x i < x j → y i < y j)
    (h : SpinLinePlanes P hθ f μ allowed)
    (hf : ∀ a, Function.Injective (V a).fibre)
    (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t a b, Forward (SignedOrder.line x I t) a b → B.regular t a b)
    (hcross : B.CompactInvariantOfCrossedParameters (fun a ↦ ω a.val)
      (fun t ↦ ω (SignedOrder.line x I t)) ev)
    (hw : OrdinaryVariation.OnLowestCircles V (U₀) (e := SignedOrder.line x I) B reg)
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
    SpinPositiveSeries (P := P) K (U₀) x y I μ allowed S := by
  exact selected_series_of_circles (P := P) (x := x) (y := y) (I := I)
    (μ := μ) (allowed := allowed) (S := S) K (U₀) V hm hy hi ho
    (signature_line_decomposition P hθ f h) (signature_end_decomposition P hθ f h)
    (signature_angular_reverse P hθ f) hf B reg hcross hw D hl L hpos hsub

#print axioms signature_selected_series
end ClassicalFPP.SectionSix

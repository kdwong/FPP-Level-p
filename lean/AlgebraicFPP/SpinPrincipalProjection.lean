import AlgebraicFPP.SpinInitialGrading
import AlgebraicFPP.SpinImageInStages

/-! The projected genuine images in the principal series of §7.1. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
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
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (c+d) c)
  (y : Fin c → ℝ)
open OrdinaryGrading CategoryTheory
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "Z₀" => fun i : Fin c ↦ (y i : ℂ)
local notation "H₀" => ((J₀) (pairedElement (firstAxes c d) (Z₀))).val
local notation "g₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "U₀" => signaturePlane P hθ f

open SignedOrder
variable {x : Fin c → ℝ} {I : Finset (Fin c)} {μ : CompactType A₀}
  {allowed : CompactType A₀ → Prop} {X : HC.{0} ρP.pair}
local notation "ω" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable {E : Type} [AddCommGroup E] [Module ℂ E]
    (V : Grade c → OrdinaryVariation P E)
local notation "M" => (fun (t : Ray) (a : Grade c) ↦ (V a).member t)
local notation "ev" => (fun (t : Ray) (a : Grade c) ↦ (V a).evaluate t)

/-- An initial fine principal series, a compatible realization by stages,
and the ordinary normalized operators suffice. Only a single refinement
is used. No projected operator is assumed. -/
theorem projected_spin_images_of_stages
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
    (hinit : ∀ (hr : complexificationConjugation (g₀) (H₀) = H₀)
    (hp : complexificationLieEquiv P.theta (H₀) = -(H₀))
    (T : PositiveCartan (ℂ ⊗[ℝ] g₀)) (ht : T.positiveElement.val = H₀),
      letI := splitLeviPresentation P (H₀) K hP hr
      FineSpinRay (I := I) (H₀) K hP hr hp (J₀) T ht X fun S ↦
        (∀ t, Representations.IsSubquotient (M t (initial hy hi)) (S t)) ∧
        (ε = 1 → δ = 1 → OddOpposition (P := P) K x I ε δ X μ S)) :
    ProjectedSpinImages P hθ K hP f y X μ x I allowed := by
  intro hr hp T ht
  letI := splitLeviPresentation P (H₀) K hP hr
  exact spinPrincipalImages_of_initial (I := I) (X := X) (μ := μ)
    (ε := ε) (δ := δ) (x := x) (y := y) (allowed := allowed)
    (H₀) K hP hr hp (J₀) T ht (U₀) (fun t ↦ M t (initial hy hi))
    (fun S ↦ signature_selected_series (x := x) (I := I) (y := y)
      (μ := μ) (allowed := allowed) (S := S)
      P hθ K f V hm hy hi ho h hf B reg hcross hw D hl L hpos) (hinit hr hp T ht)

#print axioms projected_spin_images_of_stages
end ClassicalFPP.SectionSix

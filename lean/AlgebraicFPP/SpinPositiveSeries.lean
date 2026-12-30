import AlgebraicFPP.SpinChamberRay
import AlgebraicFPP.SpinPositiveImage

/-! Identification of the selected spin constituent using multiplicity one. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A)
  {c d ε δ : ℕ} {x y : Fin c → ℝ} {I : Finset (Fin c)}
  {X : HC.{0} ρP.pair} {μ : CompactType A} {allowed : CompactType A → Prop}
  {S : Ray → Representations.{0} P.pairCoordinates}

open Langlands.LinearAlgebraicGroups
open SignedOrder
variable (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))

/-- The opposition of the labels in the tempered decomposition is
needed only when both dimensions are odd. -/
def OddOpposition (x : Fin c → ℝ) (I : Finset (Fin c)) (ε δ : ℕ)
    (X : HC.{0} ρP.pair) (μ : CompactType A)
    (S : Ray → Representations.{0} P.pairCoordinates) : Prop :=
  ∀ J : Ray → HC.{0} ρP.pair, J origin = X →
      (∀ t, Simple (J t)) →
      (∀ t, Representations.IsSubquotient (ABPTV.inCoordinates ρP (J t))
        (S t)) →
      (∀ t, μ.Occurs (ABPTV.inCoordinates ρP (J t)).coaction) →
      SpinMultiplicityOne S μ →
        (ε = 1 → δ = 1 → Nonempty (SectionSeven.SplitData x I P K.complexPoints
          S (fun t ↦ ABPTV.inCoordinates ρP (J t)) μ))

/-- The long operator precomposed with the projection onto the chosen
tempered summand has simple image and is nonzero on the lowest type.
The other tempered summands may have distinct Langlands quotients. -/
def SelectedSpinImage (x y : Fin c → ℝ) (I : Finset (Fin c))
    (μ : CompactType A) (S : Ray → Representations.{0} P.pairCoordinates)
    {M : Ray → Grade c → Representations.{0} P.pairCoordinates}
    (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t a b, Forward (SignedOrder.line x I t) a b → B.regular t a b)
    (π : ∀ t a, M t a ⟶ M t a) : Prop :=
  ∀ a : Grade c, a.val = y → ∀ r : Refines a x I, ∀ t : Ray,
      let f := π t a ≫ B.operator t a (SignedOrder.opposite a)
        (reg t a (SignedOrder.opposite a) (r.forward _ t.property _))
      Representations.IsSubquotient (M t a) (S t) ∧
        ∃ Y : Representations.{0} P.pairCoordinates,
          Nonempty (Representations.intertwinerImage f ≅ Y) ∧ Y.IsIrreducible ∧ μ.Occurs Y.coaction

/-- The ordinary positive-image theorem on a selected tempered
summand and the analytic assertions for the regular operators.
Multiplicity one determines the simple constituent on the ray. -/
def SpinPositiveSeries (x y : Fin c → ℝ) (I : Finset (Fin c))
    (μ : CompactType A) (allowed : CompactType A → Prop)
    (S : Ray → Representations.{0} P.pairCoordinates) : Prop :=
  ∃ (M : Ray → Grade c → Representations.{0} P.pairCoordinates)
    (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t a b, Forward (SignedOrder.line x I t) a b → B.regular t a b)
    (π : ∀ t a, M t a ⟶ M t a),
    SelectedSpinImage (P := P) x y I μ S B reg π ∧
    (∀ τ, allowed τ →
      ∃ D : CompactCoordinates K.complexPoints (typeAt K.complexPoints τ) M,
        OnWalls U τ (D.operators (e := SignedOrder.line x I) B reg) ∧
        ConstantCrossings (D.operators (e := SignedOrder.line x I) B reg) ∧
        ∀ a : Grade c, a.val = y → ∃ p : D.W a →ₗ[ℂ] D.W a, ∀ t, D.transition (π t a) = p)

theorem SpinPositiveSeries.chambers
    (hop : OddOpposition (P := P) K x I ε δ X μ S)
    (h : SpinPositiveSeries (P := P) K U x y I μ allowed S) :
    SpinChamberRay (P := P) K U x y I ε δ X μ allowed S := by
  obtain ⟨M,B,reg,π,himg,hc⟩ := h
  intro J hJ hs hq hμ hm
  refine ⟨hop J hJ hs hq hμ hm,?_⟩
  intro τ hτ
  obtain ⟨D,hw,hf,hπ⟩ := hc τ hτ
  refine ⟨D.operators (e := SignedOrder.line x I) B reg,hw,hf,?_⟩
  intro a ha r
  obtain ⟨p,hp⟩ := hπ a ha
  refine ⟨p,fun t ↦ ?_⟩
  obtain ⟨hsub,Y,⟨eY⟩,hirr,hocc⟩ := himg a ha r t
  have h := compact_positive_image (S := M) (μ := μ) (τ := τ) (t := t)
    (a := a) (b := SignedOrder.opposite a) K (J t) (hs t) hsub (hq t) (hμ t) (hm t)
    (π t a ≫ B.operator t a (SignedOrder.opposite a)
      (reg t a (SignedOrder.opposite a) (r.forward _ t.property _))) Y eY hirr hocc D
  rw [D.transition_comp, hp t] at h
  exact h

end ClassicalFPP.SectionSeven

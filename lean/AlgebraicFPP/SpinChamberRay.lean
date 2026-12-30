import AlgebraicFPP.SpinOrderedImage
import AlgebraicFPP.SpinProjectedExchange

/-! Standard operators on a regular split face. Only the positive image
and restrictions at individual walls enter as representation-theoretic inputs. -/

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

def SpinChamberRay (x y : Fin c → ℝ) (I : Finset (Fin c)) (ε δ : ℕ)
    (X : HC.{0} ρP.pair) (μ : CompactType A) (allowed : CompactType A → Prop)
    (S : Ray → Representations.{0} P.pairCoordinates) : Prop :=
  ∀ J : Ray → HC.{0} ρP.pair, J origin = X →
      (∀ t, Simple (J t)) →
      (∀ t, Representations.IsSubquotient (ABPTV.inCoordinates ρP (J t))
        (S t)) →
      (∀ t, μ.Occurs (ABPTV.inCoordinates ρP (J t)).coaction) →
      SpinMultiplicityOne S μ →
        (ε = 1 → δ = 1 → Nonempty (SectionSeven.SplitData x I P K.complexPoints
          S (fun t ↦ ABPTV.inCoordinates ρP (J t)) μ)) ∧
        (∀ τ : CompactType A, allowed τ → ∃ T : Operators (SignedOrder.line x I),
          OnWalls U τ T ∧ ConstantCrossings T ∧
          ∀ a : Grade c, a.val = y → ∀ r : Refines a x I,
            ∃ p : T.W a →ₗ[ℂ] T.W a, ∀ t : Ray,
            Nonempty (OrderedImage (typeAt K.complexPoints τ)
              (compactAt K.complexPoints (ABPTV.inCoordinates ρP (J t)))
              ((T.operator t a (SignedOrder.opposite a) (r.forward _ t.property _)).comp p)))

theorem spinRayExchangeFor_of_chambers (M : LineMotion d x I)
    (hy : ∀ i, 0 < y i) (hi : Function.Injective y)
    (ho : ∀ i j, x i < x j → y i < y j)
    (h : SpinChamberRay (P := P) K U x y I ε δ X μ allowed S) :
    SpinRayExchangeFor (P := P) K x I ε δ (fun τ ↦ ProjectedLineFactor U τ d x I)
      X μ allowed S := by
  intro J hJ hs hq hμ hm
  obtain ⟨hop,hops⟩ := h J hJ hs hq hμ hm
  refine ⟨hop,fun τ hτ ↦ ?_⟩
  obtain ⟨T,hw,hf,hL⟩ := hops τ hτ
  have hr := initial_refines M hy hi ho
  obtain ⟨p,hp⟩ := hL _ rfl hr
  exact intertwiners_of_walls U τ (typeAt K.complexPoints τ)
    (fun t ↦ compactAt K.complexPoints (ABPTV.inCoordinates ρP (J t)))
    T hw hf hr p hp

end ClassicalFPP.SectionSeven

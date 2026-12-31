import AlgebraicFPP.SpinPositiveSeries
import AlgebraicFPP.RestrictedLongImage

/-! The projected spin operator from the positive long image of
one tempered summand, with its prescribed quotient map. -/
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
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  {c : ℕ} {x y : Fin c → ℝ} {I : Finset (Fin c)}
  {μ : CompactType A}
  {S : Ray → Representations.{0} P.pairCoordinates}

open Langlands.LinearAlgebraicGroups
open SignedOrder

open Representations

/-- The long image theorem is needed only on the selected tempered
summand. The compact projection on the whole induction gives precisely
that image, including at a singular parameter. -/
theorem SelectedSpinImage.of_tempered_restrictions
    {M : Ray → Grade c → Representations.{0} P.pairCoordinates}
    (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t a b, Forward (SignedOrder.line x I t) a b → B.regular t a b)
    (W : Ray → Grade c → Representations.{0} P.pairCoordinates)
    (i : ∀ t a, W t a ⟶ M t a) (q : ∀ t a, M t a ⟶ W t a)
    (hret : ∀ t a, i t a ≫ q t a = 𝟙 (W t a))
    (hsub : ∀ a : Grade c, a.val = y → ∀ t, IsSubquotient (M t a) (S t))
    (himage : ∀ a : Grade c, a.val = y → ∀ r : Refines a x I, ∀ t : Ray,
      let f := i t a ≫ B.operator t a (SignedOrder.opposite a)
        (reg t a (SignedOrder.opposite a) (r.forward _ t.property _))
      (intertwinerImage f).IsIrreducible ∧ μ.Occurs (intertwinerImage f).coaction) :
    SelectedSpinImage (P := P) x y I μ S B reg (fun t a ↦ q t a ≫ i t a) := by
  intro a ha r t
  let op := B.operator t a (SignedOrder.opposite a)
    (reg t a (SignedOrder.opposite a) (r.forward _ t.property _))
  obtain ⟨e,_⟩ := projected_long_iso (i t a) (q t a) (hret t a) op
  exact ⟨hsub a ha t,intertwinerImage (i t a ≫ op),⟨e⟩,himage a ha r t⟩

#print axioms SelectedSpinImage.of_tempered_restrictions
end ClassicalFPP.SectionSeven

import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualFrame

/-! The stationary and ordered flags for the mixed induction. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

namespace MixedFrame
open OrdinaryGrading OrdinaryGrading.SplitMatrices
variable {s t : ℕ} {α : Weight s} {β : Weight t} (C : Cut α β)
    {D : CompactWeightData P}
    {e : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ D.h}
    {o : PlaneSigns (rank α β) (zeroLength β) 0 1}
    {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    {R₁ : PairedLines (Fin (rank α β) × Bool) J₀} {Θ : Matrix J₀ J₀ ℂ}
    (M : MixedFrame C.fit e o R₁ Θ)
    {x : Fin (rank α β) → ℝ} {h : ℝ}

local notation "I₀" => moving C.degree x h

include K in
theorem ordered (hr : P.AdjointDefinedOverReal) {m : ℕ} (pl : Planes m C.degree x h) :
    ∃ a b, BlockOrders x (I₀) a b ∧
    ∃ (pc : (splitLevi P (M.F.H a.val)).Presentation)
      (pl₀ : (splitLevi P (M.F.H (face x a))).Presentation),
    ∃ (G : PlaneFlags P (splitLevi P (M.F.H a.val)) (Fin (rank α β) → ℂ) (rank α β))
      (_ : CommonInner M.F (rationalStabilizerRestriction P.adjoint (M.F.H (face x a)))
        (2*M.n⁻¹) G (parameter 2 x) (parameter 2 (slope (I₀)))
        (splitLevi P (M.F.H (face x a))) a x (I₀))
      (rot : Fin (rank α β) → AlgebraicGroupLieAlgebra ℂ
        (rationalStabilizerCoordinate P.adjoint (M.F.H a.val))),
    (∀ d, IsFlag P (rationalStabilizerRestriction P.adjoint (M.F.H a.val))
      (M.F.H d.val) (G.flag d)) ∧
    (∀ d X, (G.split d).projection X = (M.F.dualAxes a M.nz M.perp).coordinates X.val) ∧
    ∀ i, ((splitLevi P (M.F.H a.val)).inclusion (rot i)).val =
      (2:ℂ) • (D.h.incl (pairedPlane C.fit (signedAxes e o) i)).val := by
  obtain ⟨a,b,orders⟩ := block_orders x (I₀)
  let := splitLeviPresentation P (M.F.H a.val) K hr (M.F.real _)
  let := splitLeviPresentation P (M.F.H (face x a)) K hr (M.F.real _)
  obtain ⟨G,hG,hproj,⟨U⟩⟩ := M.F.stationary a K hr M.nz M.perp M.norm pl orders 2
  obtain ⟨rot,hgen⟩ := PlaneFlags.rotations_at_grade C e o (a := a) M.W M.turns
  exact ⟨a,b,orders,inferInstance,inferInstance,G,U,rot,hG,hproj,hgen⟩

#print axioms ordered
end MixedFrame
end ClassicalFPP.SectionSeven

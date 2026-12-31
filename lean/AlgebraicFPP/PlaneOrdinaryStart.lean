import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneProductInputs
import AlgebraicFPP.PlaneAffineIntegrals

/-! Containment in ordinary induction at the initial parameter. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 710000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

namespace MixedFrame
open SpinClifford
open OrdinaryGrading OrdinaryGrading.SplitMatrices
variable {r b : ℕ} {fit : r ≤ b}
    {D : CompactWeightData P} {e : Basis (Fin r ⊕ Fin b) ℂ D.h}
    {o : PlaneSigns r b 0 1}
    {J : Type} [Fintype J] [DecidableEq J]
    {R : PairedLines (Fin r × Bool) J} {Θ : Matrix J J ℂ}
    (M : MixedFrame fit e o R Θ)
    {a : Grade r} [pc : (splitLevi P (M.F.H a.val)).Presentation]
    (G : PlaneFlags P (splitLevi P (M.F.H a.val)) (Fin r → ℂ) r)
    (Z : Representations.{0} (splitLevi P (M.F.H a.val)))
    (rot : Fin r → AlgebraicGroupLieAlgebra ℂ
      (rationalStabilizerCoordinate P.adjoint (M.F.H a.val)))


/-- A standard module before any deformation, with the individual
degree labels and the ordinary split character specified. -/
def OrdinaryStart (Y : Representations.{0} P.pairCoordinates)
    (k : Fin r → ℕ) (x : Fin r → ℝ) : Prop :=
  ∃ Z : Representations.{0} (splitLevi P (M.F.H a.val)),
    Z.IsIrreducible ∧ M.DiscreteProduct a.val Z k ∧
    ∃ d, Dominant x d ∧ IsSubquotient Y (G.series Z (parameter 2 x) d)

theorem at_origin (Z : Representations.{0} (splitLevi P (M.F.H a.val)))
    (Y : Representations.{0} P.pairCoordinates)
    (x : Fin r → ℝ) (I : Finset (Fin r))
    (h : ∃ d, Dominant x d ∧ IsSubquotient Y (G.series Z (parameter 2 x) d)) :
    ∃ d, Dominant (SignedOrder.line x I origin) d ∧
      IsSubquotient Y (G.member Z (parameter 2 x) (parameter 2 (slope I)) origin d) := by
  obtain ⟨d,hd,hs⟩ := h
  refine ⟨d,?_,?_⟩
  · rw [show SignedOrder.line x I origin = x from funext (fun i ↦ by
      simp only [SignedOrder.line,move,show origin.val = 0 by rfl,ite_self,add_zero])]
    exact hd
  change IsSubquotient Y (G.series Z (parameter 2 x + (origin.val:ℂ) • parameter 2 (slope I)) d)
  rw [show origin.val = 0 from rfl,Complex.ofReal_zero,zero_smul,add_zero]
  exact hs

#print axioms at_origin
end MixedFrame
end ClassicalFPP.SectionSeven

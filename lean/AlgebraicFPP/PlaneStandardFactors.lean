import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneClosedWalls
import AlgebraicFPP.PlaneOrderedNaturality
import AlgebraicFPP.PlaneProductInputs

/-! The commuting algebra at zero and the normalized integral for a discrete coefficient. -/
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

local notation "S₀" x:arg => splitLevi P (M.F.H (face x a))
local notation "H₀" x:arg => rationalStabilizerRestriction P.adjoint (M.F.H (face x a))

/-- The conclusions of the commuting algebra theorem for one unitary induction. -/
structure ZeroCommutant {B m : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing m] [LieAlgebra ℂ m] {N : GKCoordinates B m} [N.Presentation]
    (X : Representations.{0} N) : Prop where
  finite : FiniteDimensional ℂ (X ⟶ X)
  split : ∀ {V : Representations.{0} N} (f : V ⟶ X),
    Function.Injective (linearMap f) → ∃ p : X ⟶ V, f ≫ p = 𝟙 V

/-- Restrictions in stages for the same system of associated flags.
The zero induction, the adjacent factors and the long operator use
one normalization. -/
def StandardFactors : Prop :=
  ∃ L : M.F.ClosedIntegrals (G.seriesEvaluation Z),
    L.adjacent (R := R) (θ := Complex.I) (n := M.n) (fun i ↦ (1/2:ℂ) • rot i) ∧
    ∀ (x : Fin r → ℝ) (s : ℝ) (l : Fin r → ℕ)
      [pt : (S₀ x).Presentation]
      (U : CommonInner M.F (H₀ x) (2*M.n⁻¹) G
        (parameter 2 x) (parameter 2 (slope (moving l x s))) (S₀ x) a x (moving l x s)),
    ∃ h : ZeroCommutant ((U.I.parameterFunctor (Orientation.zeroTwist U.I) pt.preservesBracket).obj Z),
      U.NormalizedStages Z h.finite h.split D
        (G.onLine Z (parameter 2 x) (parameter 2 (slope (moving l x s))) L.family)

#print axioms StandardFactors
end MixedFrame
end ClassicalFPP.SectionSeven

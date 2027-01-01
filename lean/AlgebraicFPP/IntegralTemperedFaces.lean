import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagComparison
import AlgebraicFPP.IntegralUnitaryCommutant

/-! The zero induction, restriction of the integral to a single wall,
and factorization over a face of the closed positive chamber. -/

noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

open SplitMatrices
namespace BlockAxes
variable {R : IntegralDatum} (M : BlockAxes P R J)
variable (a : Grade R.blockNumber) [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
    (hr : P.AdjointDefinedOverReal) [pr : (splitLevi P (M.F.H a.val)).Presentation]
    {I : Finset (Fin R.f)}
local notation "xx" => R.exponents
local notation "ν" => R.parameterAt R.scalarCoordinates R.x


open IntegralDatum Langlands.HarishChandra
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
variable (D : PlaneFlags P (splitLevi P (M.F.H a.val)) (Fin R.blockNumber → ℂ) R.blockNumber)
    (Z : Representations.{0} (splitLevi P (M.F.H a.val)))
    (E : CompactWeightData P)
    (α : Representation ℂ K.K R.LargeSpace) (ρ : Representation ℂ K.K R.SmallSpace)

/-- Unitary induction at parameter zero inside the common Levi. -/
def TemperedOnFaces : Prop :=
  ∀ {I : Finset (Fin R.f)} (_hs : Refines a R.exponents (R.movingBlocks I))
      [_pQ : (splitLevi P (M.F.H (interiorParameter R.exponents (R.movingBlocks I)))).Presentation]
      (T : Grouped M.F (rationalStabilizerRestriction P.adjoint (M.F.H (interiorParameter R.exponents (R.movingBlocks I))))
        M.n⁻¹ D (ν) (R.lineDirection R.scalarCoordinates I)
        (splitLevi P (M.F.H (interiorParameter R.exponents (R.movingBlocks I)))) a (xx) (R.movingBlocks I)),
      UnitaryInduction (T.innerModule Z)

/-- Values of the associated standard integrals in the compact picture.
The inclusion of a simple summand is only required to act pointwise.
The identity between the two normalized operators is a consequence. -/
def NormalizedOnFlags (w : Basis (Fin R.r → Bool × ℕ) ℂ Z.V) : Prop :=
  ∃ L : M.F.BlockIntegrals (R := R) (D.seriesEvaluation Z),
    L.wallValues (D := D) (Z := Z) K α ρ w ∧
    ∀ {I : Finset (Fin R.f)} (hs : Refines a R.exponents (R.movingBlocks I))
      [_pQ : (splitLevi P (M.F.H (interiorParameter R.exponents (R.movingBlocks I)))).Presentation]
      (T : Grouped M.F (rationalStabilizerRestriction P.adjoint (M.F.H (interiorParameter R.exponents (R.movingBlocks I))))
        M.n⁻¹ D (ν) (R.lineDirection R.scalarCoordinates I)
        (splitLevi P (M.F.H (interiorParameter R.exponents (R.movingBlocks I)))) a (xx) (R.movingBlocks I))
      (h : MixedFrame.ZeroCommutant (T.innerModule Z)),
      ∀ t, FixedRoots R.d (interiorParameter R.exponents (R.movingBlocks I))
          (SignedOrder.line R.exponents (R.movingBlocks I) t) →
        Nonempty (PositiveIntegral.Factored
          ((T.stage Z h).inductionAt t) E ((T.stage Z h).stages t)
          (L.to_opposite (D := D) (Z := Z) hs t))

theorem NormalizedOnFlags.integral {w : Basis (Fin R.r → Bool × ℕ) ℂ Z.V}
    (u : M.TemperedOnFaces a D Z)
    (h : M.NormalizedOnFlags a K D Z E α ρ w) : M.IntegralFormula a K D Z E α ρ w :=
  h.elim fun L H ↦
    ⟨L, H.1, @fun I hs pQ T ↦
      let c := (@u I hs pQ T).commutant
      ⟨c, @H.2 I hs pQ T c⟩⟩

#print axioms NormalizedOnFlags.integral
end BlockAxes
end ClassicalFPP.OrdinaryGrading

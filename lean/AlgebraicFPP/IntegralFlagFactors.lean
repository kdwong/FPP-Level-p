import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagSelectedImage
import AlgebraicFPP.IntegralFlagLocal
import AlgebraicFPP.IntegralFlagStage

/-! The factorization on associated chambers and the positive image on
a simple summand of the tempered induction on the stationary face. -/

noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

variable (a : Grade R.blockNumber) [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
    (hr : P.AdjointDefinedOverReal) [pr : (splitLevi P (M.F.H a.val)).Presentation]
    {I : Finset (Fin R.f)}
local notation "H₀" => M.F.H a.val
local notation "u" => rationalStabilizerRestriction P.adjoint H₀
local notation "xx" => R.exponents
local notation "J₀" => R.movingBlocks I
local notation "par" => SignedOrder.line (xx) (J₀)
local notation "z₀" => interiorParameter (xx) (J₀)
local notation "ν" => R.parameterAt R.scalarCoordinates R.x
local notation "ξ" => R.lineDirection R.scalarCoordinates I


open IntegralDatum Langlands.HarishChandra
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
variable (D : PlaneFlags P (splitLevi P (M.F.H a.val)) (Fin R.blockNumber → ℂ) R.blockNumber)
    (Z : Representations.{0} (splitLevi P (M.F.H a.val)))
    (E : CompactWeightData P)
    (α : Representation ℂ K.K R.LargeSpace) (ρ : Representation ℂ K.K R.SmallSpace)

/-- The compact restrictions of the ordinary intertwiners and the
Langlands image theorem, applied only after passing to simple
tempered inducing representations. -/
def Factors : Prop :=
  ∃ L : M.F.BlockIntegrals (R := R) (D.seriesEvaluation Z),
    L.Local (D := D) (Z := Z) K α ρ ∧
    ∀ {I : Finset (Fin R.f)} (hs : Refines a R.exponents (R.movingBlocks I))
      [pQ : (splitLevi P (M.F.H (interiorParameter R.exponents (R.movingBlocks I)))).Presentation]
      (T : Grouped M.F (rationalStabilizerRestriction P.adjoint (M.F.H (interiorParameter R.exponents (R.movingBlocks I))))
        M.n⁻¹ D (ν) (R.lineDirection R.scalarCoordinates I)
        (splitLevi P (M.F.H (interiorParameter R.exponents (R.movingBlocks I)))) a (xx) (R.movingBlocks I)),
      ∃ h : MixedFrame.ZeroCommutant (T.innerModule Z),
      ∀ t, FixedRoots R.d (interiorParameter R.exponents (R.movingBlocks I))
          (SignedOrder.line R.exponents (R.movingBlocks I) t) →
        Nonempty (IntegralComparison.RestrictedPositive
          ((T.stage Z h).inductionAt t) E ((T.stage Z h).stages t)
          (L.to_opposite (D := D) (Z := Z) hs t))

#print axioms Factors
end BlockAxes
end ClassicalFPP.OrdinaryGrading

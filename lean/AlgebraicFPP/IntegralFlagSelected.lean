import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagFactors
import AlgebraicFPP.IntegralFlagLocalQuotient

/-! The long integral on the real block deformation has a single
simple image in the stationary tempered summand selected at the origin. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 260000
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


open SectionFour PlaneFlags
local notation "Ix" => Fin R.blockNumber ⊕ Fin R.blockNumber
local notation "ax" => (Sum.elim id id : Ix → Fin R.blockNumber)
local notation "W₀" => D.member Z (ν) (ξ)
set_option maxRecDepth 4250

include hr in
theorem selected
    (hF : IsFlag P (u) (H₀) (D.flag a))
    (hD : ∀ X, (D.split a).projection X = (M.dual a).coordinates X.val)
    (hf : FiniteTypeMultiplicities Z.coaction)
    (H : M.Factors a K D Z E α ρ)
    (h₀ : R.d = 0 → ∀ a b : Grade R.blockNumber, Adjacent a b → ∀ i j, Crosses a b i j →
      ax i = ax j → ∀ η, M.F.BlockCone (R := R) η b a)
    (hI : R.Admissible I) (hs : Refines a R.exponents (R.movingBlocks I))
    (U : CompactType A) {J₁ : Representations.{0} P.pairCoordinates}
    (q : Quiver.Hom ((W₀) origin a) J₁)
    (hsur : Function.Surjective (Representations.linearMap q)) (hj : J₁.IsIrreducible)
    (hl : E.IsLowest J₁.coaction U) :
    FixedImage (P := P) K α ρ (columnTypes (R := R) K α ρ) U I (fun t ↦ (W₀) t a) := by
  let := splitLeviPresentation P (M.F.H (z₀)) K hr (M.F.real _)
  let T := Classical.choice (M.grouped_at a K hr (I := I) hs D hF hD)
  exact T.at_local_quotient (D := D) (Z := Z) (I := I) (R := R)
    (F := M.F) (a := a) K H.choose hf hs E U (H.choose_spec.2 hs T)
    q hsur hj hl α ρ H.choose_spec.1 hI h₀

#print axioms selected
end BlockAxes
end ClassicalFPP.OrdinaryGrading

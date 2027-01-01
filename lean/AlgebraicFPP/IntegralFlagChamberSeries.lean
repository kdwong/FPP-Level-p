import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagInChamber
import AlgebraicFPP.IntegralFlagSelectedAll
import AlgebraicFPP.PlaneEqualStabilizers

/-! The same order of the inducing blocks works for every admissible
set of moving real lines. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 410000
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
local notation "JJ" => R.movingBlocks I
local notation "par" => SignedOrder.line (xx) (JJ)
local notation "z₀" => interiorParameter (xx) (JJ)
local notation "ν" => R.parameterAt R.scalarCoordinates R.x
local notation "ξ" => R.lineDirection R.scalarCoordinates I


open IntegralDatum Langlands.HarishChandra
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
variable (D : PlaneFlags P (splitLevi P (M.F.H a.val)) (Fin R.blockNumber → ℂ) R.blockNumber)
    (Z : Representations.{0} (splitLevi P (M.F.H a.val)))
    (E : CompactWeightData P)
open SectionFour PlaneFlags Module
local notation "Ix" => Fin R.blockNumber ⊕ Fin R.blockNumber
local notation "ax" => (Sum.elim id id : Ix → Fin R.blockNumber)
local notation "N" => D.flag a
local notation "S" => D.split a
variable {m n ε δ : ℕ} {α : SectionSix.Weight m} {β : Weight n}
  {A₀ g₂ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₂] [LieAlgebra ℝ g₂]
  [FiniteDimensional ℝ g₂] [IsSemisimple ℝ g₂] [IsKilling ℂ (ℂ ⊗[ℝ] g₂)]
  {P₀ : CartanPair A₀ g₂} [ρP₀ : P₀.pairCoordinates.Presentation] {D₀ : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D₀.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}


include hr in
theorem on_chamber [PreconnectedSpace K.K]
    (hF : IsFlag P (u) (H₀) (D.flag a))
    (hD : ∀ X, (D.split a).projection X = (M.dual a).coordinates X.val)
    (hfin : FiniteTypeMultiplicities Z.coaction)
    (habs : R.d = 0 → ∀ a b : Grade R.blockNumber, Adjacent a b → ∀ i j, Crosses a b i j →
      ax i = ax j → ∀ η, M.F.BlockCone (R := R) η b a)
    (hy : ∀ i, 0 < a.val i) (hi : Function.Injective a.val)
    (ho : ∀ i j, R.exponents i < R.exponents j → a.val i < a.val j)
    (hα : Antitone α)
    (shape : R.HasShape (smallRow β (zeroLength α) ε δ) (zeroLength α) ε δ)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hZ : Z.IsIrreducible)
    (Y₀ : DefiningActions (R := R) K.complexPoints (M.lineAxes N S a hD).vector P)
    (Y : InducingAxes N Z Y₀.small hr)
    (H : M.Factors a K D Z E Y₀.large (Y₀.small.comp K.complexPoints))
    (e' : Basis (Fin (zeroLength α) ⊕ Fin (retainedRank β (zeroLength α) ε δ)) ℂ (Dual ℂ E.h))
    (X₁ : RationalAction K.complexPoints Y₀.large)
    (X₂ : RationalAction K.complexPoints (Y₀.small.comp K.complexPoints))
    (hrr : Y₀.small = pointRepresentation (B := ℂ ⊗[ℝ] A) (V := R.SmallSpace) X₂.action)
    (p : Reselection E)
    (left : RowOrder p.t (fun i ↦ e' (.inl i)))
    (right : RowOrder p.t (fun i ↦ e' (.inr i)))
    (large : LargeRowAxes e' X₁ (Y₀.small.comp K.complexPoints) ε)
    (small : SmallRowAxes e' Y₀.large X₂ δ)
    (r : D₀.h →ₗ[ℂ] E.h)
    (cartan : TailCartan e e' (SectionFive.zeroLength_le α) (retained_le β (zeroLength α) ε δ) r)
    (J₀ : Representations.{0} P.pairCoordinates)
    (hb : IntegralPlanes D₀ e)
    (F : RetainedPositions D₀ X μ (integralRows e α β) h23 E r
      (integralRows e' (tailWeight α (SectionFive.zeroLength_le α))
        (smallRow β (zeroLength α) ε δ)) hr J₀)
    (hn : E.HasKillingNorm)
    (hs : J₀.IsIrreducible)
    (h₀ : ProjectsOnto
      (D.series Z (ν) a) J₀)
    (hl : ∀ U, E.IsHighestWeight U
        (integralRows e' 0 (smallRow β (zeroLength α) ε δ)) → U.Occurs J₀.coaction →
        E.IsLowest J₀.coaction U)
    (hd : ∀ I, R.Admissible I →
      InducingWeight N Z S (ν) (R.lineDirection R.scalarCoordinates I))
    (hf : ∀ I, R.Admissible I →
      FrameSymmetry N Z S (ν) (R.lineDirection R.scalarCoordinates I))
    : R.OrdinarySeries e X μ h23 α β ε δ :=
  series_in_chamber (R := R) (P := P) (α := α) (β := β) (e := e) (X := X) (h23 := h23) (μ := μ) (ε := ε) (δ := δ) N Z S R.scalarCoordinates K hα shape hr h24 hZ hF.surjective
    (D.span a) (D.intersection a) (M.lineAxes N S a hD) Y₀ Y E e' X₁ X₂ hrr p left right
    large small r cartan J₀ hb F hn hs h₀ hl hd hf
    (fun I hI U hU ↦ M.selected_all a K hr D Z E Y₀.large (Y₀.small.comp K.complexPoints)
      (I := I) hF hD hfin H habs hy hi ho h₀ hs hI U hU)

#print axioms on_chamber
end BlockAxes
end ClassicalFPP.OrdinaryGrading

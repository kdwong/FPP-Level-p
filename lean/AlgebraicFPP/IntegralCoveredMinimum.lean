import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralRetainedMinimum
import AlgebraicFPP.PrincipalCompactMetric
import ClassicalFPP.SectionSevenCoveredFactor
import AlgebraicFPP.PlaneTailWeight
import AlgebraicFPP.StarWholePosition

/-! Equality of the ordering of costs on a retained row for all four parities. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing


open SectionSix
variable {A₀ A₁ g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]

  {P : CartanPair A₀ g₀} {D : CompactWeightData P} [ρP : P.pairCoordinates.Presentation]
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation] {D₁ : CompactWeightData P₁}
  {J : Representations.{0} P₁.pairCoordinates}
  {X : HC.{0} ρP.pair} {δ : CompactType A₀} {μ : Dual ℂ D.h}
  {h23 : ABPTV.Theorem23Statement P} {p : D.h →ₗ[ℂ] D₁.h}
  {ν : Dual ℂ D₁.h}
variable {a b r t : ℕ}
  {E : Basis (Fin a ⊕ Fin b) ℂ D.h} {F : Basis (Fin r ⊕ Fin t) ℂ D₁.h}
  {hr : r ≤ a} {ht : t ≤ b}

open SectionSix
variable {ε δ₀ : ℕ} {α : Weight a} {β : Weight b}

theorem CoveredFactor.lowest_of_integral_tail {hP₁ : P₁.AdjointDefinedOverReal}
    {s : PlaneSigns a b ε δ₀}
    (H : CoveredFactor D X δ (integralRows (s.basis E.dualBasis) α β) h23 D₁ p
      (integralRows ((s.tail hr ht).basis F.dualBasis) (tailWeight α hr) (tailWeight β ht))
      (P₁.pairCoordinatesConjugation hP₁) J)
    (K₁ : ABPTV.CompactRealization A₁)
    (U : SpinTorus D E) (U₁ : SpinTorus D₁ F)
    (h₀ : CompactShift E.dualBasis ε δ₀) (h₁ : CompactShift F.dualBasis ε δ₀)
    (g₀' : ∃ d : ℝ, 0 < d ∧ ∀ i j, D.weightForm (E.dualBasis i) (E.dualBasis j) =
      if i = j then d else 0)
    (g₁' : ∃ d : ℝ, 0 < d ∧ ∀ i j, D₁.weightForm (F.dualBasis i) (F.dualBasis j) =
      if i = j then d else 0)
    (π : TailProjection (s.basis E.dualBasis) ((s.tail hr ht).basis F.dualBasis) p hr ht)
    {τ : CompactType A₁} (ho : τ.Occurs J.coaction)
    (hw : D₁.IsHighestWeight τ
      (integralRows ((s.tail hr ht).basis F.dualBasis) (tailWeight α hr) (tailWeight β ht))) :
    D₁.IsLowest J.coaction τ := by
  refine ⟨ho,_,hw,fun τ' w hw' ha ↦ ?_⟩
  cases H with
  | mk I _ hη L real _ σ occ S =>
    let Z := I.selectedLevi h23
    have hcost := L.factor_cost_le _ D₁ (K₁.real_points hP₁) real Z.irreducible
      Z.parameter Z.character Z.lowest Z.weight_shift occ S hw' ha
    exact (π.unorient s).cost_le h₀ h₁ g₀' g₁' (U.real_highest I.highest) (U₁.real_highest ha)
      (by simpa only [Basis.dualBasis_repr,hη] using
        (integral_rows_tail_eval (hr := hr) (ht := ht) (D := D) (D₁ := D₁)
         (α := α) (β := β) s E F)) hcost

#print axioms CoveredFactor.lowest_of_integral_tail
end ClassicalFPP.SectionSeven

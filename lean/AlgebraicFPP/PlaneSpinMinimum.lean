import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSelectedMinimum
import AlgebraicFPP.PlaneRetainedEvaluation

/-! The two signed highest weights restrict to the same entries on the retained coordinates. -/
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


theorem CoveredFactor.lowest_on_spin_rows {hP₁ : P₁.AdjointDefinedOverReal}
    {α : Weight a} {β : Weight b} {s : PlaneSigns a b 0 1}
    (H : CoveredFactor D X δ (spinRows (s.basis E.dualBasis) α β) h23 D₁ p
      (spinRows ((s.tail hr ht).basis F.dualBasis) (tailWeight α hr) (tailWeight β ht))
      (P₁.pairCoordinatesConjugation hP₁) J)
    (K₁ : ABPTV.CompactRealization A₁)
    (U : SpinTorus D E) (U₁ : SpinTorus D₁ F)
    (G : PlaneCoordinates D E) (G₁ : PlaneCoordinates D₁ F)
    (π : TailProjection (s.basis E.dualBasis) ((s.tail hr ht).basis F.dualBasis) p hr ht)
    {τ : CompactType A₁} (ho : τ.Occurs J.coaction)
    (hw : D₁.IsHighestWeight τ
      (spinRows ((s.tail hr ht).basis F.dualBasis) (tailWeight α hr) (tailWeight β ht))) :
    D₁.IsLowest J.coaction τ :=
  H.lowest_on_mixed_factor K₁ U U₁ G G₁ (π.unorient s)
    (spin_rows_tail_eval (D := D) (D₁ := D₁) s E F) ho hw

#print axioms CoveredFactor.lowest_on_spin_rows
end ClassicalFPP.SectionSeven

import AlgebraicFPP.UnitaryInducedInequality
import AlgebraicFPP.UnitaryMinimumCost
import AlgebraicFPP.UnitarySelectedExistence

/-! Lowest compact type of the simple constituent selected by angular induction. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
open Langlands.HarishChandra Representations

/-- Every subquotient satisfies the inequality in each central
direction defining the parabolic. -/
theorem InInducedSeries.row_le {X : Representations.{0} P}
    (hX : C.InInducedSeries d X) (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral)
    (ho : (F.compactType μ hμ).Occurs X.coaction)
    (b : Fin d.length → ℝ) (hb : StrictMono b) :
    d.rowEvaluation d.lowestWeight b ≤ d.rowEvaluation μ b := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := hX
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  obtain ⟨Z,hZ,hs⟩ := Q.selected_subquotient hQ
  have hu : GK.IsSubquotient X (Q.induceBlock Z) := by
    obtain ⟨S,i,q,hi,hq⟩ := hs
    exact ⟨S,i,q,mono_of_injective i hi,epi_of_surjective q hq⟩
  have he := Q.principal_weight_inequality hc hd hZ μ hμ
    (ABPTV.occurs_of_gk_subquotient R R.linearReductivity hu (F.compactType μ hμ) ho)
    b hb
  rwa [d.rowEvaluation_eq,d.rowEvaluation_eq] at he

/-- The norm bound holds in every subquotient of the specified
cohomological induction. No simplicity is needed for the inequality. -/
theorem InInducedSeries.cost_le {X : Representations.{0} P}
    (hX : C.InInducedSeries d X) (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral)
    (ho : (F.compactType μ hμ).Occurs X.coaction) : d.lowestWeight.cost ≤ μ.cost :=
  d.minimum_cost hd μ hμ (hX.row_le hc hd μ hμ ho _ (d.costGrade_strict hd))

theorem InInducedSeries.lowest_of_occurs {X : Representations.{0} P}
    (hX : C.InInducedSeries d X) (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (ho : (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs X.coaction) :
    F.IsLowestOnModule X d.lowestWeight :=
  ⟨_,ho,hX.cost_le hc hd⟩

/-- The prescribed lowest type selects a simple Harish–Chandra
module, uniquely up to isomorphism, from all the inductions attached
to the given datum. -/
theorem exists_lowest_constituent {B D : Type}
    [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)
    (hc : C.HasStandardCompactTypes) (hd : d.IsValid) :
    ∃ X : HC.{0} R.pair, Simple X ∧ C.InInducedSeries d (ABPTV.inCoordinates R X) ∧
      F.IsLowestOnModule (ABPTV.inCoordinates R X) d.lowestWeight ∧
      ∀ Y : Representations.{0} P, Y.IsIrreducible → C.InInducedSeries d Y →
        F.IsLowestOnModule Y d.lowestWeight → Nonempty (ABPTV.inCoordinates R X ≅ Y) := by
  obtain ⟨X,hx,hX,hm,hu⟩ := Q.exists_selected_once hc hd
  refine ⟨X,hx,hX,hX.lowest_of_occurs hc hd hm.occurs,?_⟩
  rintro Y hy hY ⟨_,ho,_⟩
  exact hu Y hy hY ho

end UnitaryMatrixCoordinates

end ClassicalFPP

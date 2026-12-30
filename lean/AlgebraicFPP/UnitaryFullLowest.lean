import AlgebraicFPP.UnitaryAllLowest
import AlgebraicFPP.UnitaryPrincipalOccurrence

/-! All lowest types of the full induction of a Levi principal series. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

theorem induced_in_series {Z : Representations.{0} Q.leviPair}
    (hZ : Q.IsPrincipalSeries Z) :
    C.InInducedSeries d (Q.induceBlock Z) :=
  ⟨B,D,_,_,_,_,Q,Q.selects_iff_induced.mpr
    ⟨Z,hZ,Q.induceBlock Z,𝟙 _,𝟙 _,fun _ _ e ↦ e,fun y ↦ ⟨y,rfl⟩⟩⟩

theorem orientation_once (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    (s : Fin d.length → Bool) :
    (F.compactType (d.orient s).lowestWeight (d.orient_valid hd s).2.2.2.2.2.2).OccursOnce
      (Q.induceBlock Z).coaction :=
  (Q.withOrientations s).principal_lowest_once hc (d.orient_valid hd s) (Z := Z) hZ

/-- Before passing to a simple constituent all orientations occur.
The assertion includes singular parallelograms, and uses only the
standard compact types. -/
theorem full_lowest_iff (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    (μ : UnitaryWeight p q) :
    F.IsLowestOnModule (Q.induceBlock Z) μ ↔
      ∃ s : Fin d.length → Bool, μ = (d.orient s).lowestWeight := by
  have h := Q.induced_in_series hZ
  constructor
  · rintro ⟨hμ,ho,hmin⟩
    exact (h.minimum_type hc hd μ hμ ho
      (hmin _ _ (Q.principal_lowest_once hc hd hZ).occurs)).1
  rintro ⟨s,rfl⟩
  exact (h.oriented s).lowest_of_occurs hc (d.orient_valid hd s)
    (Q.orientation_once hc hd hZ s).occurs

theorem full_lowest_once (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral)
    (hl : F.IsLowestOnModule (Q.induceBlock Z) μ) :
    (F.compactType μ hμ).OccursOnce (Q.induceBlock Z).coaction := by
  obtain ⟨s,rfl⟩ := (Q.full_lowest_iff hc hd hZ μ).mp hl
  exact Q.orientation_once hc hd hZ s

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP

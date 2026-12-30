import AlgebraicFPP.UnitaryInducedLowest
import AlgebraicFPP.UnitaryOrientedMinimum
import AlgebraicFPP.UnitaryPacketOrientations
import AlgebraicFPP.UnitaryPacketMultiplicity

/-! Classification and multiplicity of all lowest types in the unitary realization. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}
open Representations UnitarySection

/-- A compact type of minimum possible norm in any subquotient
of the full induction is obtained by reversing parallelograms.
Every such type in the subquotient has multiplicity one. -/
theorem InInducedSeries.minimum_type (hX : C.InInducedSeries d X)
    (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral)
    (ho : (F.compactType μ hμ).Occurs X.coaction) (hm : μ.cost ≤ d.lowestWeight.cost) :
    (∃ s : Fin d.length → Bool, μ = (d.orient s).lowestWeight) ∧
      (F.compactType μ hμ).OccursOnce X.coaction := by
  obtain ⟨s,rfl⟩ := d.oriented_of_minimum hd μ hμ (hX.row_le hc hd μ hμ ho) hm
  exact ⟨⟨s,rfl⟩,(hX.oriented s).occurs_once hc (d.orient_valid hd s) ho⟩

/-- The lowest compact types of the selected irreducible module
are precisely the changes of orientation away from the walls. -/
theorem lowest_iff_oriented (std : C.IsStandard) (hd : d.IsValid)
    (μ : UnitaryWeight p q) :
    F.IsLowest d μ ↔ ∃ s : Fin d.length → Bool, μ = (d.orient s).lowestWeight ∧
      ∀ k : d.Wall, s k.val = false := by
  have hX : C.InInducedSeries d (F.representation d) := (std.2.2 d hd).2.2
  have e (s : Fin d.length → Bool) :
      Nonempty (F.representation d ≅ F.representation (d.orient s)) ↔
        ∀ k : d.Wall, s k.val = false := by
    have h := oriented_iso_iff std hd (fun _ ↦ false) s
    rw [UnitaryBlockDatum.orient_none] at h
    exact h.trans (forall_congr' fun _ ↦ eq_comm)
  constructor
  · rintro ⟨hμ,ho,hm⟩
    obtain ⟨h₀,ho₀,_⟩ := (std.2.2 d hd).1
    obtain ⟨⟨s,rfl⟩,_⟩ := hX.minimum_type std.1 hd μ hμ ho (hm _ h₀ ho₀)
    exact ⟨s,rfl,(e s).mp (hX.iso_of_occurrence std hd (F.irreducible d hd) s ho)⟩
  rintro ⟨s,rfl,hs⟩
  obtain ⟨f⟩ := (e s).mpr hs
  exact (F.isLowestOnModule_pairIso_iff f _).mpr (std.2.2 _ (d.orient_valid hd s)).1

theorem all_lowest_once (std : C.IsStandard) (hd : d.IsValid)
    (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral) (hl : F.IsLowest d μ) :
    (F.compactType μ hμ).OccursOnce (F.representation d).coaction := by
  have hX : C.InInducedSeries d (F.representation d) := (std.2.2 d hd).2.2
  obtain ⟨_,ho,hm⟩ := hl
  obtain ⟨h₀,ho₀,_⟩ := (std.2.2 d hd).1
  exact (hX.minimum_type std.1 hd μ hμ ho (hm _ h₀ ho₀)).2

end UnitaryMatrixCoordinates

end ClassicalFPP

import AlgebraicFPP.UnitaryFullLowest
import AlgebraicFPP.UnitaryWallModules

/-! The same minimum-norm simple constituents for every choice of the inducing coordinates. -/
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

open Langlands.HarishChandra

/-- A packet member occurs in every realization of the induction.
No irreducibility of the induction is required. -/
theorem packet_subquotient (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    {X : Representations.{0} P} (hx : C.PacketMember d X) :
    Representations.IsSubquotient X (Q.induceBlock Z) := by
  obtain ⟨s,_,_,ho,_⟩ := hx.2.2
  have hds := d.orient_valid hd s
  obtain ⟨Y,hy,hs,hm⟩ := (Q.withOrientations s).principal_selected hc hds Z hZ
  have hs' : Representations.IsSubquotient (ABPTV.inCoordinates R Y) (Q.induceBlock Z) := hs
  have hY : C.InInducedSeries d (ABPTV.inCoordinates R Y) :=
    ⟨B,D,_,_,_,_,Q,Q.selects_iff_induced.mpr ⟨Z,hZ,hs'⟩⟩
  obtain ⟨e⟩ := (hY.oriented s).unique_of_occurs (hx.2.1.oriented s) hc hds
    ((ABPTV.inCoordinates_simple R Y).mp hy) hx.1 hm.occurs ho
  exact hs'.of_isos e (Iso.refl _)

/-- For a fixed induction the simple subquotients containing a
lowest type of the full induction are exactly the packet members. -/
theorem packet_iff_full_lowest (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    {X : Representations.{0} P} :
    C.PacketMember d X ↔ X.IsIrreducible ∧
      Representations.IsSubquotient X (Q.induceBlock Z) ∧
      ∃ μ : UnitaryWeight p q, F.IsLowestOnModule (Q.induceBlock Z) μ ∧
        F.IsLowestOnModule X μ := by
  constructor
  · intro hx
    obtain ⟨s,_,hl⟩ := hx.2.2
    exact ⟨hx.1,Q.packet_subquotient hc hd hZ hx,_,
      (Q.full_lowest_iff hc hd hZ _).mpr ⟨s,rfl⟩,hl⟩
  rintro ⟨hx,hq,μ,hμ,hl⟩
  obtain ⟨s,rfl⟩ := (Q.full_lowest_iff hc hd hZ μ).mp hμ
  exact ⟨hx,⟨B,D,_,_,_,_,Q,Q.selects_iff_induced.mpr ⟨Z,hZ,hq⟩⟩,
    s,d.orient_valid hd s,hl⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP

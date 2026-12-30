import AlgebraicFPP.UnitaryAllLowest
import AlgebraicFPP.UnitaryWallModules

/-! A norm criterion for membership in the unitary packet. -/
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

/-- The lowest weights of different orientations have one compact
norm. Each occurs in an induction for every other orientation. -/
theorem orient_cost_eq (std : C.IsStandard) (hd : d.IsValid)
    (s : Fin d.length → Bool) : (d.orient s).lowestWeight.cost = d.lowestWeight.cost := by
  have hs := d.orient_valid hd s
  obtain ⟨h₀,ho₀,_⟩ := (std.2.2 d hd).1
  obtain ⟨h₁,ho₁,_⟩ := (std.2.2 _ hs).1
  have hX : C.InInducedSeries d (F.representation d) := (std.2.2 d hd).2.2
  exact le_antisymm
    ((hX.oriented s).cost_le std.1 hs _ h₀ ho₀)
    ((oriented_in_series d s std hs).cost_le std.1 hd _ h₁ ho₁)

/-- A simple subquotient belongs to the packet precisely when it
contains a type attaining the minimum of the compact norm. -/
theorem packet_iff_minimum (std : C.IsStandard) (hd : d.IsValid) :
    C.PacketMember d X ↔ X.IsIrreducible ∧ C.InInducedSeries d X ∧
      ∃ (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral),
        (F.compactType μ hμ).Occurs X.coaction ∧ μ.cost = d.lowestWeight.cost := by
  constructor
  · rintro ⟨hx,hX,s,_,hμ,ho,_⟩
    exact ⟨hx,hX,_,hμ,ho,orient_cost_eq std hd s⟩
  rintro ⟨hx,hX,μ,hμ,ho,hc⟩
  obtain ⟨⟨s,rfl⟩,_⟩ := hX.minimum_type std.1 hd μ hμ ho hc.le
  have hs := d.orient_valid hd s
  exact ⟨hx,hX,s,hs,(hX.oriented s).lowest_of_occurs std.1 hs ho⟩

/-- The signs of the zero-exponent parallelograms distinguish the
simple subquotients that attain the minimum. -/
theorem unique_wall_at_minimum (std : C.IsStandard) (hd : d.IsValid)
    (hx : X.IsIrreducible) (hX : C.InInducedSeries d X)
    (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral)
    (ho : (F.compactType μ hμ).Occurs X.coaction) (hm : μ.cost = d.lowestWeight.cost) :
    ∃! t, Nonempty (X ≅ F.wallModule d t) := by
  have hp := (packet_iff_minimum std hd).mpr ⟨hx,hX,μ,hμ,ho,hm⟩
  obtain ⟨t,⟨e⟩⟩ := hp.iso_wallModule std hd
  refine ⟨t,⟨e⟩,?_⟩
  rintro u ⟨f⟩
  exact Classical.byContradiction fun h ↦ wallModule_distinct std hd u t h ⟨f.symm.trans e⟩

end UnitaryMatrixCoordinates

end ClassicalFPP

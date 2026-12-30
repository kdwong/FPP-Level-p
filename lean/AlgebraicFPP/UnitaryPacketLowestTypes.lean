import AlgebraicFPP.UnitaryPacketCardinality
import AlgebraicFPP.UnitaryLowestCardinality

/-! Lowest compact types and their multiplicity in each simple constituent of minimal norm. -/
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

theorem PacketMember.minimum_cost (hX : C.PacketMember d X)
    (std : C.IsStandard) (hd : d.IsValid)
    (μ : UnitaryWeight p q) (hl : F.IsLowestOnModule X μ) :
    μ.cost = d.lowestWeight.cost := by
  obtain ⟨_,hs,ν,hν,ho,hνc⟩ := (packet_iff_minimum std hd).mp hX
  obtain ⟨hμ,hμo,hmin⟩ := hl
  exact le_antisymm ((hmin ν hν ho).trans_eq hνc) (hs.cost_le std.1 hd μ hμ hμo)

theorem PacketMember.lowest_once (hX : C.PacketMember d X)
    (std : C.IsStandard) (hd : d.IsValid)
    (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral)
    (hl : F.IsLowestOnModule X μ) : (F.compactType μ hμ).OccursOnce X.coaction := by
  have hc := hX.minimum_cost std hd μ hl
  obtain ⟨_,ho,_⟩ := hl
  exact (hX.2.1.minimum_type std.1 hd μ hμ ho hc.le).2

/-- In the constituent indexed by t the lowest compact types are
precisely those orientations with restriction t at the walls. -/
theorem wall_lowest_iff (std : C.IsStandard) (hd : d.IsValid)
    (t : d.Wall → Bool) (μ : UnitaryWeight p q) :
    F.IsLowestOnModule (F.wallModule d t) μ ↔
      ∃ s : Fin d.length → Bool, μ = (d.orient s).lowestWeight ∧ t = d.atWalls s := by
  constructor
  · intro hl
    have hm := wall_packet std hd t
    have hc := hm.minimum_cost std hd μ hl
    obtain ⟨hμ,ho,_⟩ := hl
    obtain ⟨⟨s,rfl⟩,_⟩ := hm.2.1.minimum_type std.1 hd μ hμ ho hc.le
    exact ⟨s,rfl,(wallModule_occurrences std hd s).2 t ho⟩
  rintro ⟨s,rfl,hs⟩
  obtain ⟨e⟩ := (wallModule_iso_iff std hd t s).mpr hs
  exact (F.isLowestOnModule_pairIso_iff e _).mpr (std.2.2 _ (d.orient_valid hd s)).1

end UnitaryMatrixCoordinates

end ClassicalFPP

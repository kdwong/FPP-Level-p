import AlgebraicFPP.UnitaryPacketOrientations
import AlgebraicFPP.UnitaryPacketMultiplicity
import AlgebraicFPP.UnitaryWallCharacters

/-! The irreducible summands parametrized by angular characters. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open UnitaryBlockDatum SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}

/-- One labelled summand for each orientation of the singular
parallelograms. -/
abbrev UnitarySignatureContext.wallModule (F : UnitarySignatureContext P p q)
    (d : UnitaryBlockDatum p q) (t : d.Wall → Bool) : Representations.{0} P :=
  F.representation (d.orient (d.wallExtension t))

namespace UnitaryMatrixCoordinates

theorem wallModule_iso_iff (std : C.IsStandard) (hd : d.IsValid)
    (t : d.Wall → Bool) (s : Fin d.length → Bool) :
    Nonempty (F.wallModule d t ≅ F.representation (d.orient s)) ↔ t = d.atWalls s := by
  rw [UnitarySignatureContext.wallModule,oriented_iso_iff std hd,funext_iff]
  simp only [wallExtension_apply,atWalls]

theorem wallModule_distinct (std : C.IsStandard) (hd : d.IsValid)
    (s t : d.Wall → Bool) (hne : s ≠ t) :
    ¬ Nonempty (F.wallModule d s ≅ F.wallModule d t) := by
  intro h
  have he := (wallModule_iso_iff std hd s (d.wallExtension t)).mp h
  apply hne
  funext k
  exact (congrFun he k).trans (d.wallExtension_apply t k)

theorem PacketMember.iso_wallModule (h : C.PacketMember d X)
    (std : C.IsStandard) (hd : d.IsValid) :
    ∃ t, Nonempty (X ≅ F.wallModule d t) := by
  obtain ⟨s,_,_,ho,_⟩ := h.2.2
  obtain ⟨e⟩ := h.2.1.iso_of_occurrence std hd h.1 s ho
  obtain ⟨f⟩ := (wallModule_iso_iff std hd (d.atWalls s) s).mpr rfl
  exact ⟨d.atWalls s,⟨e.trans f.symm⟩⟩

/-- Each oriented compact type occurs precisely in the summand
corresponding to its signs at the walls. There its multiplicity is one. -/
theorem wallModule_occurrences (std : C.IsStandard) (hd : d.IsValid)
    (s : Fin d.length → Bool) :
    let τ := F.compactType (d.orient s).lowestWeight (d.orient_valid hd s).2.2.2.2.2.2
    τ.OccursOnce (F.wallModule d (d.atWalls s)).coaction ∧
    ∀ t, τ.Occurs (F.wallModule d t).coaction → t = d.atWalls s := by
  have ht (t : d.Wall → Bool) : C.InInducedSeries d (F.wallModule d t) :=
    oriented_in_series d (d.wallExtension t) std (d.orient_valid hd (d.wallExtension t))
  constructor
  · obtain ⟨e⟩ := (wallModule_iso_iff std hd (d.atWalls s) s).mpr rfl
    have hl := (F.isLowestOnModule_pairIso_iff e _).mpr (std.2.2 _ (d.orient_valid hd s)).1
    obtain ⟨_,ho,_⟩ := hl
    exact ((ht _).oriented s).occurs_once std.1 (d.orient_valid hd s) ho
  intro t ho
  exact (wallModule_iso_iff std hd t s).mp ((ht t).iso_of_occurrence std hd
    (F.irreducible _ (d.orient_valid hd (d.wallExtension t))) s ho)

end UnitaryMatrixCoordinates

end ClassicalFPP

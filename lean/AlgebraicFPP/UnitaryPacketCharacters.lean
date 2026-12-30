import AlgebraicFPP.UnitaryInfinitesimalOrbit
import AlgebraicFPP.UnitaryPacketOrientations
import ClassicalFPP.SectionFourUnitaryMatrixCharacterTransport

/-! The actual infinitesimal character and its dominant representative on each simple constituent. -/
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

/-- Reversal of any collection of parallelograms preserves even the
order in which the signed coordinates of the blocks are listed. -/
theorem signed_list_orient (d : UnitaryBlockDatum p q) (s : Fin d.length → Bool) :
    (d.orient s).signedCoordinateList = d.signedCoordinateList := by
  simp only [UnitaryBlockDatum.signedCoordinateList,List.ofFn_eq_map,List.flatMap_map]
  rfl

/-- Every simple member of the packet has precisely the signed coordinates
of the datum as infinitesimal character, with all multiplicities. -/
theorem PacketMember.matrix_character_iff (hX : C.PacketMember d X)
    (std : C.IsStandard) (hd : d.IsValid) (ν : Fin (p + q) → ℝ) :
    C.HasMatrixInfinitesimalCharacter X ν ↔
      (List.ofFn ν).Perm d.signedCoordinateList := by
  letI : Nontrivial X.V := hX.1.1
  obtain ⟨s,hs,_,ho,_⟩ := hX.2.2
  obtain ⟨e⟩ := hX.2.1.iso_of_occurrence std hd hX.1 s ho
  obtain ⟨Λ,hΛ,hχ⟩ := unitaryMatrixRealizesBlockData_actualModule C std.2.2
    (d.orient s) hs X e.symm
  rw [signed_list_orient] at hΛ
  rw [character_iff_permutation C X Λ ν hχ]
  exact ⟨fun h ↦ h.trans hΛ,fun h ↦ h.trans hΛ.symm⟩

/-- All the simple members have the same unique decreasing representative,
also at singular characters. -/
theorem PacketMember.unique_dominant_character (hX : C.PacketMember d X)
    (std : C.IsStandard) (hd : d.IsValid) :
    ∃! Λ : Fin (p + q) → ℝ,
      Antitone Λ ∧ C.HasMatrixInfinitesimalCharacter X Λ := by
  obtain ⟨x,hx,_⟩ := (std.2.2 _ hd).2.1
  let σ := Tuple.sort (fun i ↦ -x i)
  have ha : Antitone (x ∘ σ) := fun _ _ hij ↦
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i ↦ -x i) hij)
  have hΛ := (σ.ofFn_comp_perm x).trans hx
  refine ⟨x ∘ σ,⟨ha,(hX.matrix_character_iff std hd _).mpr hΛ⟩,?_⟩
  rintro y ⟨hy,hχ⟩
  exact List.ofFn_injective (((hX.matrix_character_iff std hd y).mp hχ).trans
    hΛ.symm |>.eq_of_pairwise' hy.sortedGE_ofFn.pairwise ha.sortedGE_ofFn.pairwise)

end UnitaryMatrixCoordinates

end ClassicalFPP

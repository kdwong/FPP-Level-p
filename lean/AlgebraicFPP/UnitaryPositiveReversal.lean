import AlgebraicFPP.UnitaryPositiveGeneration
import AlgebraicFPP.UnitarySelectionUnique
import AlgebraicFPP.UnitaryBlockExact

/-! Sufficiency in the parallelogram reversal criterion. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}

/-- If the exponents of the changed parallelogram are positive,
the two labelled irreducible modules are isomorphic. The proof only
uses multiplicity one for the original compact type in its series. -/
theorem reversed_iso_of_positive (std : C.IsStandard) (hd : d.IsValid)
    (k : Fin d.length) (hk : (d.block k).IsParallelogram)
    (hx : ∀ i, 0 < (d.block k).exponent i) :
    Nonempty (F.representation d ≅ F.representation (d.reversed k)) := by
  let s : Fin d.length → Bool := fun _ ↦ false
  let t : Fin d.length → Bool := fun j ↦ decide (j = k)
  have ht := d.orient_valid hd t
  have hX : C.InInducedSeries d (F.representation d) := (std.2.2 d hd).2.2
  have hY := oriented_in_series d t std ht
  obtain ⟨_,ho,_⟩ := (std.2.2 d hd).1
  obtain ⟨_,ho',_⟩ := (std.2.2 _ ht).1
  rw [← show d.orient t = d.reversed k from d.orient_one k]
  refine hX.unique_of_occurs hY std.1 hd (F.irreducible d hd) (F.irreducible _ ht) ho ?_
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := hY
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  obtain ⟨Z,hZ,hsub⟩ := Q.selected_subquotient hQ
  exact Q.positive_occurrence k std.1 hd hk (b := t) (b' := s)
    (by simp [s,t]) (by intro l hl; simp [s,t,hl]) hx hZ hsub ho'

end UnitaryMatrixCoordinates

end ClassicalFPP

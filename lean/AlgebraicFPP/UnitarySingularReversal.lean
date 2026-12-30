import AlgebraicFPP.UnitarySimultaneousLifts
import AlgebraicFPP.UnitarySingularObstruction
import AlgebraicFPP.Symplectic.UnitaryTemperedPacket

/-! Singular parallelograms in the lowest types of a unitary constituent. -/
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

/-- All lowest types of a fixed simple constituent which arise
by reorienting the blocks must agree at every parallelogram with a
vanishing exponent. -/
theorem InInducedSeries.agree_at_walls (h : C.InInducedSeries d X)
    (hc : C.HasStandardCompactTypes) (hd : d.IsValid) (hX : X.IsIrreducible)
    (s t : Fin d.length → Bool)
    (h₁ : F.IsLowestOnModule X (d.orient s).lowestWeight)
    (h₂ : F.IsLowestOnModule X (d.orient t).lowestWeight) :
    ∀ k : d.Wall, s k.val = t k.val := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := h
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  obtain ⟨Z,hZ,hs⟩ := Q.selected_subquotient hQ
  obtain ⟨v,w,_,hv,hw',hw,hc'⟩ := Q.two_angular_lifts hc hd s t hZ hX hs h₁ h₂
  intro k
  by_contra hn
  obtain ⟨i,hi⟩ := k.property.2
  have hz : ¬ ∀ j, 0 < (d.block k.val).exponent j := fun e ↦ (e i).ne' hi
  exact Q.angular_singular_obstruction k.val hd k.property.1 hn (d.orient_valid hd t)
    hz hZ hv hw hw' hc'

/-- Necessity in the parallelogram reversal criterion, directly
from the standard block realization. -/
theorem positive_of_reversed_lowest (std : C.IsStandard) (hd : d.IsValid)
    (k : Fin d.length) (hk : (d.block k).IsParallelogram)
    (hl : F.IsLowest d (d.reversed k).lowestWeight) :
    ∀ i, 0 < (d.block k).exponent i := by
  let s : Fin d.length → Bool := fun _ ↦ false
  let t : Fin d.length → Bool := fun j ↦ decide (j = k)
  have hs : C.InInducedSeries d (F.representation d) := (std.2.2 d hd).2.2
  have ht : F.IsLowestOnModule (F.representation d) (d.orient t).lowestWeight := by
    rw [show d.orient t = d.reversed k from d.orient_one k]
    exact hl
  have h := hs.agree_at_walls std.1 hd (F.irreducible d hd) s t (std.2.2 d hd).1 ht
  intro i
  refine lt_of_le_of_ne ((hd.1 k).2.2.2 i) fun e ↦ ?_
  have he := h ⟨k,hk,i,e.symm⟩
  simp [s,t] at he

end UnitaryMatrixCoordinates

end ClassicalFPP

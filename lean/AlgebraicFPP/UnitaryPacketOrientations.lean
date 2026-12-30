import AlgebraicFPP.UnitaryStandardReversal

/-! The selected irreducible constituents for all orientations of a fixed unitary datum. -/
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

/-- Changing an orientation preserves the induced series before
selection of a constituent. -/
theorem InInducedSeries.oriented (h : C.InInducedSeries d X) (s : Fin d.length → Bool) :
    C.InInducedSeries (d.orient s) X := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := h
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  exact ⟨B,D,hB,hD,hBH,hDH,Q.withOrientations s,hQ⟩

/-- A constituent containing the indicated compact type is
isomorphic to the corresponding labelled representation. -/
theorem InInducedSeries.iso_of_occurrence (h : C.InInducedSeries d X)
    (std : C.IsStandard) (hd : d.IsValid) (hX : X.IsIrreducible)
    (s : Fin d.length → Bool)
    (ho : (F.compactType (d.orient s).lowestWeight
      (d.orient_valid hd s).2.2.2.2.2.2).Occurs X.coaction) :
    Nonempty (X ≅ F.representation (d.orient s)) := by
  have hs := d.orient_valid hd s
  have hY : C.InInducedSeries (d.orient s) (F.representation (d.orient s)) := (std.2.2 _ hs).2.2
  obtain ⟨_,ho',_⟩ := (std.2.2 _ hs).1
  exact (h.oriented s).unique_of_occurs hY std.1 hs hX (F.irreducible _ hs) ho ho'

/-- A single change away from a wall gives the same irreducible
module, for every choice of the other orientations. -/
theorem oriented_single_iso (std : C.IsStandard) (hd : d.IsValid)
    {s t : Fin d.length → Bool} (k : Fin d.length)
    (hne : s k ≠ t k) (he : ∀ l, l ≠ k → s l = t l)
    (hx : (d.block k).IsParallelogram → ∀ i, 0 < (d.block k).exponent i) :
    Nonempty (F.representation (d.orient s) ≅ F.representation (d.orient t)) := by
  by_cases hk : (d.block k).IsParallelogram
  · have hs := d.orient_valid hd s
    have hX := oriented_in_series d s std hs
    refine hX.iso_of_occurrence std hd (F.irreducible _ hs) t ?_
    obtain ⟨_,ho,_⟩ := (std.2.2 _ hs).1
    obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := hX
    letI := hB
    letI := hD
    letI := hBH
    letI := hDH
    obtain ⟨Z,hZ,hsub⟩ := Q.selected_subquotient hQ
    exact Q.positive_occurrence k std.1 hd hk hne he (hx hk) hZ hsub ho
  rw [d.orient_eq_of_not_parallelogram k hk he]
  exact ⟨Iso.refl _⟩

/-- Two orientations define isomorphic irreducible constituents
precisely when they agree on every parallelogram with a zero exponent. -/
theorem oriented_iso_iff (std : C.IsStandard) (hd : d.IsValid)
    (s t : Fin d.length → Bool) :
    Nonempty (F.representation (d.orient s) ≅ F.representation (d.orient t)) ↔
    ∀ k : d.Wall, s k.val = t k.val := by
  constructor
  · rintro ⟨e⟩
    have hs := d.orient_valid hd s
    have ht := d.orient_valid hd t
    exact (oriented_in_series d s std hs).agree_at_walls std.1 hd (F.irreducible _ hs) s t
      (std.2.2 _ hs).1 ((F.isLowestOnModule_pairIso_iff e _).mpr (std.2.2 _ ht).1)
  intro h
  refine d.orient_induction (s := s) (fun b ↦ Nonempty
    (F.representation (d.orient s) ≅ F.representation (d.orient b))) ⟨Iso.refl _⟩ ?_
  rintro k hk a b hn he ⟨e⟩
  have hx (hp : (d.block k).IsParallelogram) (i) : 0 < (d.block k).exponent i :=
    lt_of_le_of_ne ((hd.1 k).2.2.2 i) (fun hz ↦ hk (h ⟨k,hp,i,hz.symm⟩))
  obtain ⟨f⟩ := oriented_single_iso std hd k hn he hx
  exact ⟨e.trans f⟩

end UnitaryMatrixCoordinates

end ClassicalFPP

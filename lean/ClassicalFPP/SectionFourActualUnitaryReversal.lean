import ClassicalFPP.SectionFourActualUnitarySigns
import ClassicalFPP.SectionFourReversalTransport
import ClassicalFPP.SectionFourUnitaryReversalValidity
import ClassicalFPP.UnitaryBlockCharacters

/-! Reversal on the supplied datum of an actual unitary factor. -/

noncomputable section
open CategoryTheory
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  (F : UnitarySignatureContext P p q)

/-- An isomorphism of actual joint modules preserves the entire set of
lowest compact weights, including all equal minima. -/
theorem actualUnitary_lowest_pairIso_iff {Y Z : Representations.{u} P}
    (e : Y ≅ Z) (ζ : UnitaryWeight p q) :
    F.IsLowestOnModule Y ζ ↔ F.IsLowestOnModule Z ζ := by
  have hf {Y Z : Representations.{u} P} (e : Y ≅ Z)
      (hlow : F.IsLowestOnModule Y ζ) : F.IsLowestOnModule Z ζ := by
    obtain ⟨hζ, hocc, hmin⟩ := hlow
    refine ⟨hζ, ?_, ?_⟩
    · exact (leviType_occurs_pairIso_iff e
        ⟨(F.compactType ζ hζ).dim, (F.compactType ζ hζ).action,
          (F.compactType ζ hζ).simple⟩).mp hocc
    · intro ν hν hνocc
      exact hmin ν hν ((leviType_occurs_pairIso_iff e
        ⟨(F.compactType ν hν).dim, (F.compactType ν hν).action,
          (F.compactType ν hν).simple⟩).mpr hνocc)
  exact ⟨hf e, hf e.symm⟩

/-- A directional witness for the pullback form gives opposite-sign
vectors in the corresponding full compact isotypic spaces of the same
target module. No equality of infinitesimal characters is used. -/
theorem actualUnitary_directional_sign_vectors_pairIso
    {Y Z : Representations.{u} P} (e : Y ≅ Z)
    (H : Z.InvariantHermitianForm F.conjugation)
    (ζ : UnitaryWeight p q) (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hpos : F.PositiveOnModule Y (H.pullback e.hom) ζ)
    (hw : F.DirectionalWitnessOnModule Y (H.pullback e.hom) ζ ε i j) :
    ∃ (hζ : ζ.IsDominantIntegral) (hshift : (ζ.shift ε i j).IsDominantIntegral),
      ∃ u ∈ (F.compactType ζ hζ).isotypic Z.coaction,
      ∃ v ∈ (F.compactType (ζ.shift ε i j) hshift).isotypic Z.coaction,
        (H.toForm u u).re * (H.toForm v v).re < 0 := by
  obtain ⟨hζ, hshift, u, hu, v, hv, _, _, hop⟩ :=
    actualUnitary_directional_sign_vectors F Y (H.pullback e.hom) ζ ε i j hpos hw
  let τ₀ : LeviCompactType (ℂ ⊗[ℝ] A) :=
    ⟨(F.compactType ζ hζ).dim, (F.compactType ζ hζ).action, (F.compactType ζ hζ).simple⟩
  let τ₁ : LeviCompactType (ℂ ⊗[ℝ] A) :=
    ⟨(F.compactType (ζ.shift ε i j) hshift).dim,
      (F.compactType (ζ.shift ε i j) hshift).action,
      (F.compactType (ζ.shift ε i j) hshift).simple⟩
  obtain ⟨u', v', hop'⟩ :=
    (leviType_opposite_signs_pairIso_iff e H τ₀ τ₁).mp ⟨⟨u, hu⟩, ⟨v, hv⟩, hop⟩
  exact ⟨hζ, hshift, u'.val, u'.property, v'.val, v'.property, hop'⟩

/-- A permitted reversal of the supplied datum of the actual factor is
an isomorphism with that same factor. The exponent condition is imposed
only on the chosen block. -/
theorem actualUnitary_permitted_reversal_isomorphic
    (hrev : F.ParallelogramReversalStatement)
    (Y : Representations.{u} P) (d : UnitaryBlockDatum p q)
    (e : Y ≅ F.representation d) (k : Fin d.length)
    (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hx : ∀ i, (d.block k).exponent i ≠ 0) :
    Nonempty (Y ≅ F.representation (d.reversed k)) := by
  obtain ⟨e'⟩ := (hrev d k hd hk).mpr hx
  exact ⟨e.trans e'⟩

/-- The reversed prescribed compact weight is lowest in the actual
factor. Its occurrence follows from the supplied standard realization
and the permitted reversal theorem, without a reversed-occurrence
hypothesis. -/
theorem actualUnitary_permitted_reversal_lowest
    (C : UnitaryMatrixCoordinates F) (hstandard : C.IsStandard)
    (hrev : F.ParallelogramReversalStatement)
    (Y : Representations.{u} P) (d : UnitaryBlockDatum p q)
    (e : Y ≅ F.representation d) (k : Fin d.length)
    (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hx : ∀ i, (d.block k).exponent i ≠ 0) :
    F.IsLowestOnModule Y (d.reversed k).lowestWeight := by
  have hd' := unitaryDatum_reversed_isValid d k hd
  have hlow := (hstandard.2.2 (d.reversed k) hd').1
  obtain ⟨e'⟩ := actualUnitary_permitted_reversal_isomorphic F hrev Y d e k hd hk hx
  exact (actualUnitary_lowest_pairIso_iff F e' _).mpr hlow

end ClassicalFPP.SectionFour

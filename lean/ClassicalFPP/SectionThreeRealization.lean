import SharedGK.Subquotients.Subobjects
import ClassicalFPP.SectionThreeClassicalRange
import ClassicalFPP.ZuckermanDerived
import ClassicalFPP.PairSubquotients

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.SectionThree

open Representations

universe u

/-- A nonzero comparison between irreducible joint modules is an actual
isomorphism. Both the Lie action and the compact coaction are preserved. -/
theorem pair_comparison_bijective_of_irreducible
    {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{u} P}
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) (f : X ⟶ Y) (hf : f ≠ 0) :
    Function.Bijective (linearMap f) := by
  letI := X.coaction
  letI := Y.coaction
  let K := stableKernel (morphism_intertwines f)
  let R := stableImage (morphism_intertwines f)
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    change v = 0
    rcases hX.2 K.carrier K.stable with hK | hK
    · have hmem : v ∈ K.carrier := hv
      simpa only [hK, TauCeti.Subcomodule.mem_bot] using hmem
    · exfalso
      apply hf
      apply Representations.hom_ext
      apply LinearMap.ext
      intro w
      have hmem : w ∈ K.carrier := hK ▸ TauCeti.Subcomodule.mem_top w
      exact hmem
  · rcases hY.2 R.carrier R.stable with hR | hR
    · exfalso
      apply hf
      apply Representations.hom_ext
      apply LinearMap.ext
      intro v
      have hmem : linearMap f v ∈ R.carrier :=
        TauCeti.Comodule.Hom.mem_range.mpr ⟨v, rfl⟩
      simpa only [hR, TauCeti.Subcomodule.mem_bot, Representations.linearMap_zero,
        LinearMap.zero_apply] using hmem
    · intro w
      have hmem : w ∈ R.carrier := hR ▸ TauCeti.Subcomodule.mem_top w
      exact TauCeti.Comodule.Hom.mem_range.mp hmem

/-- The comparison used after the good-range inequalities gives an
isomorphism, rather than an equality of infinitesimal characters. -/
def irreduciblePairComparisonIso
    {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{u} P}
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) (f : X ⟶ Y) (hf : f ≠ 0) :
    X ≅ Y :=
  Representations.isoOfBijective f (pair_comparison_bijective_of_irreducible hX hY f hf)

/-- A nonzero irreducible subquotient of an irreducible joint module is
isomorphic to that module. No comparison map from the entire module to
the selected constituent is assumed. -/
theorem nonempty_iso_of_irreducible_subquotient
    {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{u} P}
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) (hsub : Representations.IsSubquotient X Y) :
    Nonempty (X ≅ Y) := by
  obtain ⟨N, i, q, hi, hq⟩ := hsub
  letI := N.coaction
  letI : Nontrivial X.V := hX.1
  obtain ⟨x, hx⟩ := exists_ne (0 : X.V)
  obtain ⟨v, hv⟩ := hq x
  have hqv : linearMap q v ≠ 0 := by rw [hv]; exact hx
  letI := Y.coaction
  let R := stableImage (morphism_intertwines i)
  have hisurj : Function.Surjective (linearMap i) := by
    rcases hY.2 R.carrier R.stable with hR | hR
    · exfalso
      have hvR : linearMap i v ∈ R.carrier :=
        TauCeti.Comodule.Hom.mem_range.mpr ⟨v, rfl⟩
      have hiv : linearMap i v = 0 := by
        simpa only [hR, TauCeti.Subcomodule.mem_bot] using hvR
      have hv0 : v = 0 := hi (hiv.trans (map_zero _).symm)
      exact hqv (by rw [hv0, map_zero])
    · intro y
      have hy : y ∈ R.carrier := hR ▸ TauCeti.Subcomodule.mem_top y
      exact TauCeti.Comodule.Hom.mem_range.mp hy
  let E := Representations.isoOfBijective i ⟨hi, hisurj⟩
  let f : Y ⟶ X := E.inv ≫ q
  have hfi : i ≫ f = q := by
    change i ≫ (E.inv ≫ q) = q
    rw [← Category.assoc, show i ≫ E.inv = 𝟙 N from E.hom_inv_id, Category.id_comp]
  have hf : f ≠ 0 := by
    intro hf
    have hq0 : q = 0 := by simpa [hf] using hfi.symm
    exact hqv (by simp only [hq0, Representations.linearMap_zero, LinearMap.zero_apply])
  exact ⟨(irreduciblePairComparisonIso hY hX f hf).symm⟩

end ClassicalFPP.SectionThree

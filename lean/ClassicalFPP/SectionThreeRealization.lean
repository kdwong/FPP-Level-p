import ClassicalFPP.SectionThreeClassicalRange
import ClassicalFPP.ZuckermanDerived
import ClassicalFPP.PairSubquotients

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.SectionThree

open PairModule

universe u

/-- A nonzero comparison between irreducible pair modules is an actual
isomorphism. Both the Lie action and the compact coaction are preserved. -/
theorem pair_comparison_bijective_of_irreducible
    {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : AlgebraicPair A g} {X Y : PairModule.{u} P}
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
      apply PairModule.hom_ext
      apply LinearMap.ext
      intro w
      have hmem : w ∈ K.carrier := hK ▸ TauCeti.Subcomodule.mem_top w
      exact hmem
  · rcases hY.2 R.carrier R.stable with hR | hR
    · exfalso
      apply hf
      apply PairModule.hom_ext
      apply LinearMap.ext
      intro v
      have hmem : linearMap f v ∈ R.carrier :=
        TauCeti.Comodule.Hom.mem_range.mpr ⟨v, rfl⟩
      simpa only [hR, TauCeti.Subcomodule.mem_bot, PairModule.linearMap_zero,
        LinearMap.zero_apply] using hmem
    · intro w
      have hmem : w ∈ R.carrier := hR ▸ TauCeti.Subcomodule.mem_top w
      exact TauCeti.Comodule.Hom.mem_range.mp hmem

/-- The comparison used after the good-range inequalities gives an
isomorphism, rather than an equality of infinitesimal characters. -/
def irreduciblePairComparisonIso
    {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : AlgebraicPair A g} {X Y : PairModule.{u} P}
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) (f : X ⟶ Y) (hf : f ≠ 0) :
    X ≅ Y :=
  PairModule.isoOfBijective f (pair_comparison_bijective_of_irreducible hX hY f hf)

/-- A subquotient is a quotient of a submodule: both maps preserve the
Lie action and compact coaction, the inclusion is injective, and the
quotient map is surjective. -/
def IsPairSubquotient
    {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : AlgebraicPair A g} (X Y : PairModule.{u} P) : Prop :=
  ∃ (N : PairModule.{u} P) (i : N ⟶ Y) (q : N ⟶ X),
    Function.Injective (linearMap i) ∧ Function.Surjective (linearMap q)

/-- A nonzero irreducible subquotient of an irreducible pair module is
isomorphic to that module. No comparison map from the entire module to
the selected constituent is assumed. -/
theorem nonempty_iso_of_irreducible_subquotient
    {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : AlgebraicPair A g} {X Y : PairModule.{u} P}
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) (hsub : IsPairSubquotient X Y) :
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
  let E := PairModule.isoOfBijective i ⟨hi, hisurj⟩
  let f : Y ⟶ X := E.inv ≫ q
  have hfi : i ≫ f = q := by
    change i ≫ (E.inv ≫ q) = q
    rw [← Category.assoc, show i ≫ E.inv = 𝟙 N from E.hom_inv_id, Category.id_comp]
  have hf : f ≠ 0 := by
    intro hf
    have hq0 : q = 0 := by simpa [hf] using hfi.symm
    exact hqv (by simp only [hq0, PairModule.linearMap_zero, LinearMap.zero_apply])
  exact ⟨(irreduciblePairComparisonIso hY hX f hf).symm⟩

open LieAlgebra

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀}

/-- The realization step in Lemmas 3.4 and 3.5. Once good-range
irreducibility and a nonzero comparison with the designated module are
supplied, that module has a proper good-range realization, hence also a
proper weakly good realization. The comparison itself is not inferred
from inequalities or from an infinitesimal character. -/
theorem proper_good_range_realization_of_irreducible_comparison
    (Q : ProperThetaStableParabolic P B) (Z : PairModule.{u} Q.leviPair)
    (param : Module.Dual ℂ Q.C.h)
    (hHC : Z.IsHarishChandra) (hZ : Z.IsIrreducible)
    (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (hgood : ∀ β, 0 < Q.shiftedPairing param β)
    (X : HCModule P V) (hX : X.toPairModule.IsIrreducible)
    (hInd : (Q.rightCohomologicalInduction Q.degree Z).IsIrreducible)
    (f : Q.rightCohomologicalInduction Q.degree Z ⟶ X.toPairModule) (hf : f ≠ 0) :
    X.HasProperGoodRangeRealization ∧ X.HasProperWeaklyGoodRangeRealization := by
  let E := irreduciblePairComparisonIso hInd hX f hf
  have hind : Q.IsCohomologicallyInduced Q.degree Z X.toPairModule :=
    (Q.isCohomologicallyInduced_iff_nonempty_iso_right Q.degree Z X.toPairModule).mpr
      ⟨E.symm⟩
  have hreal : X.HasProperGoodRangeRealization :=
    ⟨B, inferInstance, inferInstance, Q, Z, param, hHC, hZ, hχ, hgood, hind⟩
  exact ⟨hreal, hreal.weaklyGood⟩

/-- The selected-subquotient formulation of the realization step in
Lemmas 3.4 and 3.5. The supplied lowest-type correspondence selects a
subquotient of actual middle-degree cohomological induction. Good-range
irreducibility then identifies that subquotient with the entire induction. -/
theorem proper_good_range_realization_of_selected_subquotient
    (Q : ProperThetaStableParabolic P B) (Z : PairModule.{u} Q.leviPair)
    (param : Module.Dual ℂ Q.C.h)
    (hHC : Z.IsHarishChandra) (hZ : Z.IsIrreducible)
    (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (hgood : ∀ β, 0 < Q.shiftedPairing param β)
    (X : HCModule P V) (hX : X.toPairModule.IsIrreducible)
    (hInd : (Q.rightCohomologicalInduction Q.degree Z).IsIrreducible)
    (hselected : IsPairSubquotient X.toPairModule
      (Q.rightCohomologicalInduction Q.degree Z)) :
    X.HasProperGoodRangeRealization ∧ X.HasProperWeaklyGoodRangeRealization := by
  obtain ⟨E⟩ := nonempty_iso_of_irreducible_subquotient hX hInd hselected
  have hind : Q.IsCohomologicallyInduced Q.degree Z X.toPairModule :=
    (Q.isCohomologicallyInduced_iff_nonempty_iso_right Q.degree Z X.toPairModule).mpr ⟨E⟩
  have hreal : X.HasProperGoodRangeRealization :=
    ⟨B, inferInstance, inferInstance, Q, Z, param, hHC, hZ, hχ, hgood, hind⟩
  exact ⟨hreal, hreal.weaklyGood⟩

end ClassicalFPP.SectionThree

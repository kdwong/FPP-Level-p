import ClassicalFPP.SelectedComparisonHermitianForm
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer

noncomputable section

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["derivedOrdinaryComparison_hermitianDualFactorization",
    "derivedOrdinaryComparison_hermitianDualIso",
    "derivedOrdinaryComparison_kernel_eq_annihilator",
    "selectedIsPairSubquotient_derivedOrdinaryComparison_hc",
    "exists_selectedSource_inside_derivedComparisonImage_hc"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option maxHeartbeats 1050000

open CategoryTheory Opposite WithConv Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {d : CompactWeightData P}
  (C : BottomLayerCartan d Q) (δ : CompactType A₀)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => P.compactTypePairLift C.ambientPoints δ
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
  (P.compactLiePair_adjoint C.ambientPoints)
local notation "γP" => P.pairCoordinatesConjugation C.realAdjoint
local notation "γL" => Q.leviPairConjugation C.realAdjoint
local notation "Dₐ" => restrictedHermitianDualFunctor γP C.ambientPoints P.preservesBracket

/-- The actual selected constituent is already a subquotient of the
right compact cohomology of the irreducible ordinary comparison image.
The prescribed compact type detects the subquotient through the map
from that cohomology to right cohomological induction. -/
theorem selectedIsPairSubquotient_derivedOrdinaryComparison_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) (F : ABPTV.BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hq : letI := δ.action; letI := F.source.coaction; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.quotient)))) :
    Representations.IsSubquotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
      ((zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
        Q.restriction.toCoalgHom.toLinearMap Q.degree).obj
          (intertwinerImage (Q.normalizedOppositeToCoinduced Z))) := by
  let Γ := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap Q.degree
  let a := Γ.map (Q.ordinaryComparisonImageInclusion Z)
  have hocc' := C.exists_compactLiftHom_of_occurs δ (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) hocc
  have ha := (C.derivedIrreducibleOrdinaryComparison_compactHom_surjective Eₐ Eₗ Z hZ param hχ
    (ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi)
    (C.normalizedLevi_grading_of_occurring_highestWeight Z param hχ τ ξ hτ hτocc)).2 δ τ ξ hδ hτ hτocc
  exact isPairSubquotient_of_compactHom_surjective P.k.incl
    (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)
    T a F.inclusion F.quotient F.injective hX hocc' ha
    (C.compactLift_postcompose_bijective δ F.quotient hq).surjective

/-- The prescribed quotient has a single realization inside the derived
comparison image. Its source has the same multiplicity spaces as the
original source at every matched determinant shift. -/
theorem exists_selectedSource_inside_derivedComparisonImage_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (Z : Representations.{u} Q.leviPair) (F : ABPTV.BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hq : letI := δ.action; letI := F.source.coaction; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines F.quotient)))) :
    let Γ := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
      Q.restriction.toCoalgHom.toLinearMap Q.degree
    let f := Γ.map (Q.normalizedOppositeToCoinduced Z)
    let J := intertwinerImage f
    let a : J ⟶ Q.rightCohomologicalInduction Q.degree Z :=
      ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines
    ∃ (N : Representations.{u} P.pairCoordinates) (k : N ⟶ J) (c : N ⟶ F.source),
      Function.Injective (linearMap k) ∧ Function.Injective (linearMap c) ∧
      k ≫ a = c ≫ F.inclusion ∧ Function.Surjective (linearMap (c ≫ F.quotient)) ∧
      Function.Bijective (fun n : T ⟶ (R).obj N ↦ n ≫ (R).map (c ≫ F.quotient)) ∧
      ∀ (κ : CompactType A₀) (σ : LeviCompactType B) (ζ : C.Weight),
        d.IsHighestWeight κ (ζ + C.noncompactShift) →
        C.IsLeviHighestWeight σ ζ → σ.Occurs Z.coaction →
        Function.Bijective (fun n : P.compactTypePairLift C.ambientPoints κ ⟶ (R).obj N ↦
          n ≫ (R).map c) := by
  let Γ := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap Q.degree
  let f := Γ.map (Q.normalizedOppositeToCoinduced Z)
  let J := intertwinerImage f
  let a : J ⟶ Q.rightCohomologicalInduction Q.degree Z :=
    ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines
  obtain ⟨N, k, c, hk, hc, he, hN⟩ :=
    exists_intersection_restrictLieHom_bijective P.k.incl
      (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)
      a F.inclusion Subtype.val_injective F.injective
  have hall (κ : CompactType A₀) (σ : LeviCompactType B) (ζ : C.Weight)
      (hκ : d.IsHighestWeight κ (ζ + C.noncompactShift))
      (hσ : C.IsLeviHighestWeight σ ζ) (hσocc : σ.Occurs Z.coaction) :=
    hN (P.compactTypePairLift C.ambientPoints κ)
      (C.comparisonImage_compactHom_bijective_of_highestWeight
        Eₐ Eₗ Z param hχ κ σ ζ hκ hσ hσocc).surjective
  have hcomp : Function.Bijective (fun n : T ⟶ (R).obj N ↦
      n ≫ (R).map (c ≫ F.quotient)) := by
    simpa only [Function.comp_def, Functor.map_comp, ← Category.assoc] using
      (C.compactLift_postcompose_bijective δ F.quotient hq).comp (hall δ τ ξ hδ hτ hτocc)
  refine ⟨N, k, c, hk, hc, he, surjective_of_nonzero_of_irreducible (c ≫ F.quotient)
    (show (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible from hX) ?_, hcomp, hall⟩
  have hlift := C.exists_compactLiftHom_of_occurs δ (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) hocc
  obtain ⟨j, hj⟩ := hlift
  obtain ⟨n, hn⟩ := hcomp.surjective j
  intro hzero
  apply hj
  change n ≫ (R).map (c ≫ F.quotient) = j at hn
  exact hn.symm.trans (by rw [hzero, Functor.map_zero, Limits.comp_zero])

/-- The prescribed irreducible constituent is a subquotient of the
nondegenerate Hermitian quotient retaining all matched multiplicities. -/
theorem exists_hermitianBottomLayerModule_with_selectedSubquotient_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (Z : Representations.{u} Q.leviPair) (F : ABPTV.BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (b : Z.InvariantHermitianForm γL) (hb : b.toForm.Nondegenerate)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hd : C.compactDominant (ξ + C.noncompactShift))
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ) :
    ∃ (N : Representations.{u} P.pairCoordinates) (H : N.InvariantHermitianForm γP),
      H.toForm.Nondegenerate ∧ Representations.IsSubquotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) N ∧
      (∀ (κ : CompactType A₀) (σ : LeviCompactType B) (ζ : C.Weight),
        σ.Occurs Z.coaction → C.IsLeviHighestWeight σ ζ → C.compactDominant (ζ + C.noncompactShift) →
        d.IsHighestWeight κ (ζ + C.noncompactShift) →
        let Tκ := P.compactTypePairLift C.ambientPoints κ
        Nonempty ((Tκ ⟶ (R).obj N) ≃ₗ[ℂ]
          (Tκ ⟶ (R).obj (Q.rightCohomologicalInduction Q.degree Z)))) := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite Q.ambient_preservesBracket
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactOppositeParabolicPair_preservesBracket C.ambientPoints C.leviPoints)
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactLieAtLeviGroup_preservesBracket C.ambientPoints)
  have hchosenHermitianQuotient := Q.exists_bottomLayerComparison_radicalQuotient
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
    C.ambientPoints C.leviPoints Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq
    Z C.realAdjoint b φ C param hχ hb
  obtain ⟨Y, N, i, q, H, hi, _, hH, _, hmatched⟩ := hchosenHermitianQuotient
  obtain ⟨_, _, _, _, hqδ, hiδ, _, _, _⟩ := hmatched τ ξ δ hτocc hτ hd hδ
  obtain ⟨S, k, c, hk, _, _, hcast⟩ :=
    exists_intersection_restrictLieHom_bijective P.k.incl
      (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)
      i F.inclusion hi F.injective
  have hocc' := C.exists_compactLiftHom_of_occurs δ (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) hocc
  letI : FiniteDimensional ℂ (T).V := Module.Finite.equiv ULift.moduleEquiv.symm
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full C.ambientPoints)
    C.ambient_isLinearlyReductive T
  have hsurj : Function.Surjective (linearMap (c ≫ F.quotient)) := by
    obtain ⟨f, hf⟩ := hocc'
    letI : Epi ((R).map F.quotient) := epi_of_surjective _ F.surjective
    obtain ⟨g, hg⟩ := Projective.factors f ((R).map F.quotient)
    obtain ⟨u, hu⟩ := (hcast T hiδ.surjective).surjective g
    change u ≫ (R).map c = g at hu
    have he : u ≫ (R).map (c ≫ F.quotient) = f := by
      rw [Functor.map_comp, ← Category.assoc, hu, hg]
    apply surjective_of_nonzero_of_irreducible (c ≫ F.quotient)
      (show (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible from hX)
    intro hz
    apply hf
    simpa only [hz, Functor.map_zero, Limits.comp_zero] using he.symm
  refine ⟨N, H, hH, ?_, ?_⟩
  · exact isPairSubquotient_quotient_of_restrictLieHom_injective P.k.incl
      (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)
      T k (c ≫ F.quotient) q hk hsurj hX hocc' hqδ.injective
  · intro κ σ ζ ho ht hd' hκ
    let Tκ := P.compactTypePairLift C.ambientPoints κ
    obtain ⟨_, _, _, _, hqκ, hiκ, _, _, _⟩ := hmatched σ ζ κ ho ht hd' hκ
    let π : (Tκ ⟶ (R).obj Y) →ₗ[ℂ] (Tκ ⟶ (R).obj N) :=
      { toFun := fun f ↦ f ≫ (R).map q
        map_add' := fun f g ↦ by simp
        map_smul' := fun a f ↦ by simp }
    let ι : (Tκ ⟶ (R).obj Y) →ₗ[ℂ] (Tκ ⟶ (R).obj (Q.rightCohomologicalInduction Q.degree Z)) :=
      { toFun := fun f ↦ f ≫ (R).map i
        map_add' := fun f g ↦ by simp
        map_smul' := fun a f ↦ by simp }
    exact ⟨(LinearEquiv.ofBijective π hqκ).symm.trans (LinearEquiv.ofBijective ι hiκ)⟩

end ClassicalFPP.BottomLayerCartan

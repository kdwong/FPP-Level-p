import ClassicalFPP.PairHermitianMultiplicity
import ClassicalFPP.ComparisonImageOccurrence
import ClassicalFPP.ComparisonImageBottomLayerPairing
import ClassicalFPP.RightInductionPBWAction
import ClassicalFPP.NormalizedCohomologicalHermitianDual
import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.AlgebraicHermitianScalarUniqueness

noncomputable section

set_option maxHeartbeats 1050000

open CategoryTheory Opposite WithConv Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.PairHecke ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {d : CompactWeightData P}
  (C : BottomLayerCartan d Q) (δ : CompactType A₀)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => P.compactTypePairLift C.ambientPoints δ
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
  (P.compactLiePair_adjoint C.ambientPoints)
local notation "γP" => P.pairCoordinatesConjugation C.realAdjoint
local notation "γL" => Q.leviPairConjugation C.realAdjoint
local notation "Dₐ" => restrictedHermitianDualFunctor γP C.ambientPoints P.preservesBracket

/-- One nonzero compact map back to the prescribed type suffices for
the reverse pairing test, provided the radical quotient retains all
maps from the prescribed type. -/
theorem exists_reverse_pairing_of_compactPBWAction
    {Y N : GKModule.{u} P.pairCoordinates} (p : Y ⟶ N)
    (H : N.InvariantHermitianForm γP) (hH : H.toForm.Nondegenerate)
    (μ : C.Weight) (hδ : d.IsHighestWeight δ μ) (hμ : C.IsRealWeight μ)
    (hp : Function.Bijective (fun f : T ⟶ (R).obj Y ↦ f ≫ (R).map p))
    (W : GKModule.{u} (P.compactLiePair C.ambientPoints)) (f : W ⟶ (R).obj Y)
    (n : ℕ)
    (β : T ⟶ tensorProduct W ((R).obj (envelopingPBWPair P.pairCoordinates
      P.preservesBracket C.ambientPoints P.adjoint_differential n)) C.ambientPoints)
    (hb : β ≫ Q.compactHom_envelopingPBWAction C.ambientPoints n f ≠ 0) :
    ∃ (e : T ⟶ (R).obj Y) (a : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀))
      (w : W.V) (t : (T).V),
      (H.pullback p).toForm (linearMap e t)
        (UniversalEnvelopingAlgebra.lift ℂ Y.action a (linearMap f w)) ≠ 0 := by
  let hC := C.ambientPoints
  let b := β ≫ Q.compactHom_envelopingPBWAction hC n f
  have hb' : b ≫ (R).map p ≠ 0 :=
    fun hz ↦ hb (hp.injective (hz.trans CategoryTheory.Limits.zero_comp.symm))
  letI : FiniteDimensional ℂ (T).V := Module.Finite.equiv ULift.moduleEquiv.symm
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC)
    C.ambient_isLinearlyReductive T
  let Hₖ := H.restrictLie P.k.incl Subtype.val_injective
    (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC) P.compactLieConjugation (fun _ ↦ rfl)
  obtain ⟨bT, hbT⟩ := C.compactTypePairLift_exists_positive_reference δ μ hδ hμ
  obtain ⟨e, t, u, hu⟩ := exists_nonzero_pairing_of_compact_map
    (P.compactLiePairConjugation hC C.realAdjoint) hC (P.compactLiePair_preservesBracket hC)
    (P.compactTypePairLift_irreducible hC δ) Hₖ hH bT
    (nondegenerate_of_diagonal_positive bT.toForm hbT) (b ≫ (R).map p) hb'
  obtain ⟨e₀, he₀⟩ := hp.surjective e
  by_contra! hzero
  apply hu
  rw [← he₀]
  let v := linearMap β u
  change (H.pullback p).toForm (linearMap e₀ t)
    (linearMap (Q.compactHom_envelopingPBWAction hC n f) v) = 0
  induction v using TensorProduct.induction_on with
  | zero =>
      rw [map_zero]
      exact ((H.pullback p).toForm (linearMap e₀ t)).map_zero
  | tmul w a =>
      rw [Q.compactHom_envelopingPBWAction_apply]
      exact hzero e₀ _ w t
  | add v w hv hw =>
      rw [map_add]
      exact (((H.pullback p).toForm (linearMap e₀ t)).map_add _ _).trans
        ((congrArg₂ (· + ·) hv hw).trans (add_zero _))

/-- For a comparison submodule with the matched compact multiplicities,
it is sufficient to test reverse pairings against the prescribed type.
The selected source is intersected with that submodule before taking
the selected irreducible quotient. -/
theorem selected_shifted_multiplicity_le_of_reverse_pairing
    (X : HarishChandraAction P V) (Z : GKModule.{u} Q.leviPair)
    (F : BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (μ : C.Weight) (hδ : d.IsHighestWeight δ μ) (hμ : C.IsRealWeight μ)
    (κ : CompactType A₀) (σ : LeviCompactType B) (ζ : C.Weight)
    (hσ : C.IsLeviHighestWeight σ ζ) (hσocc : σ.Occurs Z.coaction)
    (hκ : d.IsHighestWeight κ (ζ + C.noncompactShift))
    (hd : C.compactDominant (ζ + C.noncompactShift))
    (hFi : Function.Surjective
      (fun f : T ⟶ (R).obj F.source ↦ f ≫ (R).map F.inclusion))
    (hFq : Function.Injective
      (fun f : T ⟶ (R).obj F.source ↦ f ≫ (R).map F.quotient))
    (Y : GKModule.{u} P.pairCoordinates) (iY : Y ⟶ Q.rightCohomologicalInduction Q.degree Z)
    (hiY : Function.Injective (linearMap iY)) (H : Y.InvariantHermitianForm γP)
    (hYκ : Function.Bijective
      (fun f : P.compactTypePairLift C.ambientPoints κ ⟶ (R).obj Y ↦ f ≫ (R).map iY))
    (htest :
      let W := P.compactTypePairLift C.ambientPoints κ
      ∀ f : W ⟶ (R).obj Y, f ≠ 0 →
        ∃ (e : T ⟶ (R).obj Y) (a : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀))
          (w : W.V) (t : (T).V),
          H.toForm (linearMap e t)
            (UniversalEnvelopingAlgebra.lift ℂ Y.action a (linearMap f w)) ≠ 0) :
    letI := σ.action; letI := Z.coaction; letI := κ.action; letI := X.compactAction
    Module.finrank ℂ (Hom ℂ B (Fin σ.dim → ℂ) Z.V) ≤
      Module.finrank ℂ (Hom ℂ A (Fin κ.dim → ℂ) V) := by
  let W := P.compactTypePairLift C.ambientPoints κ
  let hC := C.ambientPoints
  let hred := C.ambient_isLinearlyReductive
  letI : FiniteDimensional ℂ (T).V := Module.Finite.equiv ULift.moduleEquiv.symm
  letI : FiniteDimensional ℂ W.V := Module.Finite.equiv ULift.moduleEquiv.symm
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hred T
  letI : Projective W := projective_of_full_compact (P.compactLiePair_full hC) hred W
  obtain ⟨bT, hbT⟩ := C.compactTypePairLift_exists_positive_reference δ μ hδ hμ
  obtain ⟨bW, hbW⟩ := C.compactTypePairLift_exists_positive_reference κ _ hκ hd.1
  obtain ⟨S, j, k, hj, hk, _, hcast⟩ := exists_intersection_restrictLieHom_bijective P.k.incl
    (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
    F.inclusion iY F.injective hiY
  have hSi : Function.Surjective (fun g : T ⟶ (R).obj S ↦ g ≫ (R).map k) :=
    (hcast T hFi).surjective
  have hSq : Function.Injective (fun g : T ⟶ (R).obj S ↦ g ≫ (R).map (j ≫ F.quotient)) := by
    intro f g he
    have hfg : f ≫ (R).map j = g ≫ (R).map j := hFq (by
      simpa only [Functor.map_comp, ← Category.assoc] using he)
    apply hom_ext
    ext v
    exact hj (LinearMap.congr_fun (congrArg linearMap hfg) v)
  letI := σ.action
  letI := Z.coaction
  letI := κ.action
  letI := X.compactAction
  letI := X.admissible κ.dim κ.action κ.simple
  let eX := C.compactLiftHomEquiv κ X.toGKModule
  letI : FiniteDimensional ℂ (W ⟶ (R).obj X.toGKModule) :=
    Module.Finite.equiv eX.symm
  have hm := compactMultiplicity_le_of_reverse_pairing P.k.incl Subtype.val_injective
    (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC) γP
    P.compactLieConjugation (fun _ ↦ rfl) hC P.preservesBracket (P.compactLiePair_preservesBracket hC)
    k hk (j ≫ F.quotient) H T W (P.compactTypePairLift_irreducible hC δ)
    (P.compactTypePairLift_irreducible hC κ) bT bW
    (nondegenerate_of_diagonal_positive bT.toForm hbT)
    (nondegenerate_of_diagonal_positive bW.toForm hbW) hSi hSq htest
  let iₗ : (W ⟶ (R).obj Y) →ₗ[ℂ] (W ⟶ (R).obj (Q.rightCohomologicalInduction Q.degree Z)) :=
    { toFun := fun f ↦ f ≫ (R).map iY
      map_add' := fun f g ↦ by simp
      map_smul' := fun a f ↦ by simp }
  let eY := LinearEquiv.ofBijective iₗ hYκ
  let eI := C.compactLiftHomEquiv κ (Q.rightCohomologicalInduction Q.degree Z)
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  obtain ⟨e⟩ := C.exists_ambientMultiplicityEquiv_leviMultiplicity Eₐ.summand Eₐ.internal
    Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq
    Z param hχ κ σ ζ hκ hσ hσocc
  exact (e.finrank_eq.symm.trans (eI.finrank_eq.symm.trans eY.finrank_eq.symm)).le.trans
    (hm.trans_eq eX.finrank_eq)

/-- For a dominant determinant shift, full multiplicity in the selected
constituent follows if every nonzero copy of that shift in right
cohomological induction can be mapped back nontrivially to the
prescribed compact type by an ambient enveloping operator. -/
theorem selected_shifted_multiplicity_le_of_reverse_compactPBW
    (X : HarishChandraAction P V) (Z : GKModule.{u} Q.leviPair)
    (F : BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (b : Z.InvariantHermitianForm γL) (hb : b.toForm.Nondegenerate)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (hδdom : C.compactDominant (ξ + C.noncompactShift))
    (κ : CompactType A₀) (σ : LeviCompactType B) (ζ : C.Weight)
    (hσ : C.IsLeviHighestWeight σ ζ) (hσocc : σ.Occurs Z.coaction)
    (hκ : d.IsHighestWeight κ (ζ + C.noncompactShift))
    (hκdom : C.compactDominant (ζ + C.noncompactShift))
    (hFi : Function.Surjective
      (fun f : T ⟶ (R).obj F.source ↦ f ≫ (R).map F.inclusion))
    (hFq : Function.Injective
      (fun f : T ⟶ (R).obj F.source ↦ f ≫ (R).map F.quotient))
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (hBack :
      let W := P.compactTypePairLift C.ambientPoints κ
      ∀ f : W ⟶ (R).obj (Q.rightCohomologicalInduction Q.degree Z), f ≠ 0 →
        ∃ (n : ℕ) (e : T ⟶ tensorProduct W ((R).obj (envelopingPBWPair P.pairCoordinates
          P.preservesBracket C.ambientPoints P.adjoint_differential n)) C.ambientPoints),
          e ≫ Q.compactHom_envelopingPBWAction C.ambientPoints n f ≠ 0) :
    letI := σ.action; letI := Z.coaction; letI := κ.action; letI := X.compactAction
    Module.finrank ℂ (Hom ℂ B (Fin σ.dim → ℂ) Z.V) ≤
      Module.finrank ℂ (Hom ℂ A (Fin κ.dim → ℂ) V) := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite Q.ambient_preservesBracket
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactOppositeParabolicPair_preservesBracket C.ambientPoints C.leviPoints)
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactLieAtLeviGroup_preservesBracket C.ambientPoints)
  have hchosenPBWQuotient := Q.exists_bottomLayerComparison_radicalQuotient
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
    C.ambientPoints C.leviPoints Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq
    Z C.realAdjoint b φ C param hχ hb
  obtain ⟨Y, N, i, q, H, hi, _, hH, _, hmatched⟩ := hchosenPBWQuotient
  obtain ⟨_, _, _, _, hqδ, _, _, _, _⟩ := hmatched τ ξ δ hτocc hτ hδdom hδ
  obtain ⟨_, _, _, _, _, hiκ, _, _, _⟩ := hmatched σ ζ κ hσocc hσ hκdom hκ
  apply C.selected_shifted_multiplicity_le_of_reverse_pairing δ X Z F Eₐ Eₗ param hχ
    _ hδ hδdom.1 κ σ ζ hσ hσocc hκ hκdom hFi hFq Y i hi (H.pullback q) hiκ
  intro W f hf
  obtain ⟨n, e, he⟩ := hBack (f ≫ (R).map i) (fun hz ↦ hf (hiκ.injective (hz.trans CategoryTheory.Limits.zero_comp.symm)))
  have he' : e ≫ Q.compactHom_envelopingPBWAction C.ambientPoints n f ≠ 0 := by
    intro hz
    apply he
    rw [Q.compactHom_envelopingPBWAction_postcompose, ← Category.assoc, hz, Limits.zero_comp]
  exact C.exists_reverse_pairing_of_compactPBWAction δ q H hH _ hδ hδdom.1 hqδ W f n e he'

/-- Detection of nonzero submodules by the prescribed compact type
identifies the derived comparison image with the selected constituent
when the inducing module has a nondegenerate invariant Hermitian form. -/
theorem selectedComparisonImageIso_of_compactType_detection
    (X : HarishChandraAction P V) (hX : X.IsIrreducible)
    (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsHarishChandra)
    (b : Z.InvariantHermitianForm γL) (hb : b.toForm.Nondegenerate)
    (F : BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (hrealWeight : C.IsRealWeight (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hi : Function.Surjective (fun j : T ⟶ (R).obj F.source ↦ j ≫ (R).map F.inclusion))
    (hq : Function.Injective (fun j : T ⟶ (R).obj F.source ↦ j ≫ (R).map F.quotient))
    (hdetect : ∀ (Y : GKModule.{u} P.pairCoordinates)
      (j : Y ⟶ Q.rightCohomologicalInduction Q.degree Z),
      Function.Injective (linearMap j) → j ≠ 0 → ∃ k : T ⟶ (R).obj Y, k ≠ 0) :
    Nonempty (X.toGKModule ≅ intertwinerImage
      ((zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
        Q.restriction.toCoalgHom.toLinearMap Q.degree).map (Q.normalizedOppositeToCoinduced Z))) := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
  let Γ := zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap Q.degree
  let f := Γ.map (Q.normalizedOppositeToCoinduced Z)
  have hdetLine := Q.compactOppositeDeterminantScalarEquiv_nonempty C.ambientPoints C.leviPoints
  obtain ⟨φ⟩ := hdetLine
  let ε := Q.compactLeviOppositeDualDeterminant C.ambientPoints C.leviPoints φ
  have hinducedIso := Q.exists_bernsteinZuckermanMiddle_ambientNatIso
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite C.ambientPoints C.leviPoints
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq ε
  obtain ⟨E, _⟩ := hinducedIso
  let a := E.hom.app I ≫ f
  have ha : a ≠ 0 := by
    let _ := δ.action
    let _ := (intertwinerImage f).coaction
    let _ := τ.action
    let _ := Z.coaction
    have hchosenMultiplicityIso := C.exists_comparisonImageMultiplicityEquiv_leviMultiplicity Eₐ Eₗ Z
      param hχ δ τ ξ hδ hτ hτocc
    obtain ⟨e⟩ := hchosenMultiplicityIso
    obtain ⟨g, hg⟩ := hτocc
    intro ha₀
    have hf₀ : f = 0 := (cancel_epi (E.hom.app I)).mp (ha₀.trans Limits.comp_zero.symm)
    have hzero : e.symm g = 0 := by
      apply Hom.ext
      intro x
      have hpreimage := intertwinerToImage_surjective f ((e.symm g) x)
      obtain ⟨k, hk⟩ := hpreimage
      apply Subtype.ext
      refine (congrArg Subtype.val hk.symm).trans ?_
      change linearMap f k = 0
      exact LinearMap.congr_fun (congrArg linearMap hf₀) k
    exact hg (congrArg Hom.toLinearMap (e.symm.injective (hzero.trans e.symm.map_zero.symm)))
  let l := CompactHecke.localUnit Eₗ.summand Eₗ.internal (Singleton.singleton Eₗ.trivial)
  have hfin (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U) : letI := c; letI := Z.coaction; Module.Finite ℂ (Hom ℂ B U Z.V) :=
    Z.finite_compactHom hZ U c
  let eZ := GKModule.InvariantHermitianForm.dualIso_of_finiteMultiplicity
    Z γL C.leviPoints Q.levi_preservesBracket Eₗ.summand Eₗ.internal Eₗ.finite Eₗ.trivial Eₗ.trivial_eq b hb hfin
  have hchosenLeftDual := Q.exists_normalizedLeftDerivedHermitianDualIso C.realAdjoint
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite C.ambientPoints C.leviPoints
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq Q.degree Z
  obtain ⟨eD⟩ := hchosenLeftDual
  let e := eD ≪≫ (Q.rightCohomologicalInductionFunctor Q.degree).mapIso eZ.symm
  let q := isoOfBijective F.quotient
    ⟨P.injective_selectedQuotient_of_compactType_detection C.ambientPoints F.inclusion F.injective
      F.quotient T hq hdetect, F.surjective⟩
  let j := q.inv ≫ F.inclusion
  have hj : Function.Surjective (fun k : T ⟶ (R).obj X.toGKModule ↦ k ≫ (R).map j) := by
    intro k
    obtain ⟨u, hu⟩ := hi k
    refine ⟨u ≫ (R).map q.hom, ?_⟩
    have heq : (R).map q.hom ≫ (R).map q.inv = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id, (R).map_id]
    change (u ≫ (R).map q.hom) ≫ (R).map (q.inv ≫ F.inclusion) = k
    rw [Functor.map_comp, Category.assoc, ← Category.assoc ((R).map q.hom), heq, Category.id_comp]
    exact hu
  letI : FiniteDimensional ℂ (T).V := Module.Finite.equiv ULift.moduleEquiv.symm
  obtain ⟨r, hr⟩ := C.compactTypePairLift_exists_positive_reference δ _ hδ hrealWeight
  let lₐ := CompactHecke.localUnit Eₐ.summand Eₐ.internal (Singleton.singleton Eₐ.trivial)
  have hchosenImageIso := P.exists_comparisonImageIso_of_compactType_detection C.realAdjoint C.ambientPoints
    a ha e j (F.injective.comp (injective_of_mono q.inv)) hX C.ambient_isLinearlyReductive lₐ
    (CompactHecke.integralAtTrivial_left Eₐ.summand Eₐ.internal Eₐ.trivial Eₐ.trivial_eq)
    (CompactHecke.integralAtTrivial_one Eₐ.summand Eₐ.internal Eₐ.trivial Eₐ.trivial_eq)
    T (P.compactTypePairLift_irreducible C.ambientPoints δ) r
    (nondegenerate_of_diagonal_positive r.toForm hr) hj hdetect
  obtain ⟨J⟩ := hchosenImageIso
  obtain ⟨J', _⟩ := exists_intertwinerImageIso_of_factorization (E.hom.app I) f (𝟙 _)
    (surjective_of_epi (E.hom.app I)) (by simpa using Function.injective_id)
  exact ⟨J.symm ≪≫ (by simpa only [Category.comp_id] using J')⟩

end ClassicalFPP.BottomLayerCartan

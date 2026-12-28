import ClassicalFPP.ProjectiveCompactEvaluation
import AlgebraicFPP.HCSelectedTensorLift

noncomputable section

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory Opposite Langlands.RealCoveringGroups ClassicalFPP.PairHecke
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair) (hreal : P.AdjointDefinedOverReal)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  [pA : EnoughProjectives (Representations.{u} Q.ambientPair)]
  [pO : EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [pL : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

local notation "BP" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket Q.degree
local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.degree
local notation "RP" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC)
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "bD" => Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB
  (CompactHecke.localUnit S hS (Singleton.singleton j₀))
  (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
  (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
local notation "zD" => Q.zuckermanDerived_compactLieIso hC hB
local notation "γP" => P.pairCoordinatesConjugation hreal
local notation "γQ" => Q.ambientPairConjugation hreal
local notation "ℓA" => CompactHecke.localUnit D hD (Singleton.singleton i₀)
local notation "ℓB" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "δP" => PairHecke.derivedHermitianComparisonNatIso D hD hDfin S hS hSfin
  Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket
  γP hC γQ hB ℓA
  (CompactHecke.integralAtTrivial_left D hD i₀ h₀)
  (CompactHecke.integralAtTrivial_one D hD i₀ h₀)
  ℓB (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
  (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
  (Representations.hermitianInductionComparison Q.compactPairRestriction
    P.preservesBracket Q.ambient_preservesBracket γP hC γQ hB
    (fun _ ↦ rfl) (fun a ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal a))
    (PairHecke.bernsteinCompletedAdjunction D hD hDfin S hS hSfin
      Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket)
    (PairHecke.completedRestrictionDualIso D hD hDfin S hS hSfin
      Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket hC hB))
  Q.degree
local notation "FP" => PairHecke.bernsteinDerivedFormMap D hD hDfin S hS hSfin
  Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket γP hC γQ hB
local notation "HP" => restrictedHermitianDualFunctor γP hC P.preservesBracket

local notation "I" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "W" => (BP).obj (I)
local notation "gI" => compactLieInducedGenerator Q.oppositeParabolic
  ((Q.normalizedLevi Z).action.comp Q.oppositeLeviProjection)
local notation "X" => Q.rightCohomologicalInduction Q.degree Z
local notation "bottom" => Q.rightCohomologicalInductionBottomLayerMap hC Z hB
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)

local notation "compactInclusion" => ofMap (Q.oppositeInducedCompactSubmodule hC Z).inclusion
  (Q.oppositeInducedCompactSubmodule hC Z).inclusion_intertwines
local notation "m" => (BK).map (compactInclusion) ≫ ((bD) Q.degree).inv.app (I)

section

variable (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)

local notation "QT[" T "]" => Q.CompactOppositeNilradicalCoinvariants hC hB
  (Q.compactOppositeTypeCoefficient hC hB T)
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
attribute [local instance] imageSignatureTypeFinite imageSignatureQuotientAddGroup
  imageSignatureSourceAddGroup imageSignatureQuotientCoaction imageSignatureSourceCoaction
  imageSignatureMultiplicityAddGroup
local notation "M[" T "]" => TauCeti.Comodule.Hom ℂ B (QT[T]) (U)

local notation "ev[" T "]" => evaluation (A := B) («U» := (QT[T])) (V := (U))
local notation "bS" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ

local notation "a[" E "]" => (E).hom.app (I) ≫ (RP).map (Q.normalizedOppositeToCoinduced Z)
local notation "sgn" => ((hermitianCohomologySign Q.degree : ℤ) : ℂ)
local notation "f[" E "," HA "]" => (sgn) • FP E δP ((HA).toDualMorphism hB Q.ambient_preservesBracket)
local notation "evW" => restrictedHermitianEvaluation (W) γP hC P.preservesBracket

set_option allowUnsafeReducibility true in
attribute [local irreducible] derivedHermitianComparisonNatIso
  bernsteinDerived_compactLieIso zuckermanDerived_compactLieIso
  bernsteinFunctor zuckermanFunctor bernsteinDerived zuckermanDerived
  bernsteinDerivedFormMap

include D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ pA pO pL φ in
/-- It suffices to preserve the multiplicities of the matched compact
types that generate the required isotypic spaces in right cohomological
induction. The form on the selected quotient is fixed using those generators. -/
theorem exists_simultaneous_selectedQuotient_calibrated_lifts_of_generating_types_hc
    {d : CompactWeightData P} (C : BottomLayerCartan d Q)
    (Y : Langlands.HarishChandra.HC.{u} ρX.pair)
    (hY : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y).IsIrreducible) (F : ABPTV.BottomLayerSubquotient Q Z Y)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (hZ : bZ.toForm.Nondegenerate)
    (generators : CompactType A₀ → Prop)
    (hocc : ∃ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
      τ.Occurs Z.coaction ∧ C.IsLeviHighestWeight τ ξ ∧ C.compactDominant (ξ + C.noncompactShift) ∧
        d.IsHighestWeight δ (ξ + C.noncompactShift) ∧
        generators δ ∧ ∃ j : P.compactTypePairLift hC δ ⟶ (ResK).obj (ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y), j ≠ 0)
    (hfull : ∀ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
      τ.Occurs Z.coaction → C.IsLeviHighestWeight τ ξ → C.compactDominant (ξ + C.noncompactShift) →
      d.IsHighestWeight δ (ξ + C.noncompactShift) → generators δ →
      Function.Surjective (fun j : P.compactTypePairLift hC δ ⟶ (ResK).obj F.source ↦
        j ≫ (ResK).map F.inclusion) ∧
      Function.Bijective (fun j : P.compactTypePairLift hC δ ⟶ (ResK).obj F.source ↦
        j ≫ (ResK).map F.quotient))
    (hgen : ∀ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
      τ.Occurs Z.coaction → C.IsLeviHighestWeight τ ξ → C.compactDominant (ξ + C.noncompactShift) →
      d.IsHighestWeight δ (ξ + C.noncompactShift) →
      LinearMap.range (homTensorEvaluation (P.compactTypePairLift hC δ) ((ResK).obj (X))) ≤
        Submodule.span ℂ (Set.range fun g :
          UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) ×
            (Σ j : {j : LeviCompactType B × C.Weight × CompactType A₀ //
                j.1.Occurs Z.coaction ∧ C.IsLeviHighestWeight j.1 j.2.1 ∧
                  C.compactDominant (j.2.1 + C.noncompactShift) ∧
                  d.IsHighestWeight j.2.2 (j.2.1 + C.noncompactShift) ∧ generators j.2.2},
              (P.compactTypePairLift hC j.val.2.2 ⟶ (ResK).obj (X)) ×
                (P.compactTypePairLift hC j.val.2.2).V) ↦
          UniversalEnvelopingAlgebra.lift ℂ (X).action g.1
            (linearMap g.2.2.1 g.2.2.2))) :
    ∃ H : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y).InvariantHermitianForm γP, H.toForm.Nondegenerate ∧
      ∀ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
        τ.Occurs Z.coaction → C.IsLeviHighestWeight τ ξ → C.compactDominant (ξ + C.noncompactShift) →
        d.IsHighestWeight δ (ξ + C.noncompactShift) →
        (∃ j : τ.isotypic Z.coaction →ₗ[ℂ] F.source.V,
          (∀ v, linearMap F.inclusion (j v) ∈ LinearMap.range (linearMap (bottom))) ∧
          (∀ v, linearMap F.quotient (j v) ∈ δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y).coaction) ∧
          ∀ v w, H.toForm (linearMap F.quotient (j v)) (linearMap F.quotient (j w)) =
            bZ.toForm (v : Z.V) (w : Z.V)) ∧
          Q.HasSelectedMultiplicityComparison hC hB Z hreal bZ F H τ δ := by
  classical
  let J := {p : LeviCompactType B × C.Weight × CompactType A₀ //
    p.1.Occurs Z.coaction ∧ C.IsLeviHighestWeight p.1 p.2.1 ∧
      C.compactDominant (p.2.1 + C.noncompactShift) ∧
      d.IsHighestWeight p.2.2 (p.2.1 + C.noncompactShift)}
  let τ (n : J) := n.val.1
  let ξ (n : J) := n.val.2.1
  let δ (n : J) := n.val.2.2
  let T (n : J) := P.compactTypePairLift hC (δ n)
  have hfin (n : J) : FiniteDimensional ℂ (T n).V :=
    Module.Finite.equiv
      (ULift.moduleEquiv : (T n).V ≃ₗ[ℂ] (Fin (δ n).dim → ℂ)).symm
  have hT (n : J) : (T n).IsIrreducible := P.compactTypePairLift_irreducible hC (δ n)
  have hsimple (n : J) : letI := (T n).coaction
      ∀ N : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) (T n).V, N = ⊥ ∨ N = ⊤ :=
    P.compactTypePairLift_simple hC (δ n)
  have hrefs (n : J) :
      ∃ b : (T n).InvariantHermitianForm (P.compactLiePairConjugation hC hreal),
        ∀ v : (T n).V, v ≠ 0 → 0 < (b.toForm v v).re :=
    C.compactTypePairLift_exists_positive_reference (δ n) _ n.property.2.2.2 n.property.2.2.1.1
  choose b hp using hrefs
  obtain ⟨τ₀, ξ₀, δ₀, hτocc₀, hτ₀, hdom₀, hδ₀, hgen₀, hδocc₀⟩ := hocc
  let n₀ : J := ⟨(τ₀, ξ₀, δ₀), hτocc₀, hτ₀, hdom₀, hδ₀⟩
  have hsourceChoice := Q.exists_normalizedBottomLayerQuotientLeviPairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ
  obtain ⟨HA, hHA⟩ := hsourceChoice
  have hsignedChoice := hHA φ
  obtain ⟨E₀, hE₀, hpair⟩ := hsignedChoice
  let ε := Q.compactLeviOppositeDualDeterminant hC hB φ
  have hmiddleChoice := Q.exists_bernsteinZuckermanMiddle_ambientNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  obtain ⟨E, hE⟩ := hmiddleChoice
  have hmap := Q.compactComparison_leftBottomLayer_map D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z φ E₀ hE₀ E hE
  let a := a[E]
  have haT (n : J) : Function.Bijective
      (fun j : T n ⟶ (ResK).obj (W) ↦ j ≫ (ResK).map a) := by
    letI := hfin n
    have hchosenVector :=
      P.compactTypePairLift_highest hC d (δ n) _ n.property.2.2.2
    obtain ⟨v, hv, hcart, hpos⟩ := hchosenVector
    let K := (linearCoyoneda ℂ _).obj (op (T n))
    haveI : IsIso (K.map ((ResK).map a)) :=
      (Q.comparison_compactHom_maps_isIso D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ Z C param hχ (τ n) (ξ n) n.property.2.1 n.property.1
        (T n) (hT n) v hv hcart hpos ε E₀ a hmap).2
    exact ⟨(ModuleCat.mono_iff_injective (K.map ((ResK).map a))).mp inferInstance,
      (ModuleCat.epi_iff_surjective (K.map ((ResK).map a))).mp inferInstance⟩
  let J₀ := {j : LeviCompactType B × C.Weight × CompactType A₀ //
    j.1.Occurs Z.coaction ∧ C.IsLeviHighestWeight j.1 j.2.1 ∧
      C.compactDominant (j.2.1 + C.noncompactShift) ∧
      d.IsHighestWeight j.2.2 (j.2.1 + C.noncompactShift) ∧ generators j.2.2}
  let r (n : J₀) : J := ⟨n.val, n.property.1, n.property.2.1, n.property.2.2.1, n.property.2.2.2.1⟩
  let g₀ : J₀ := ⟨n₀.val, hτocc₀, hτ₀, hdom₀, hδ₀, hgen₀⟩
  have hm (n : J₀) := hfull (τ (r n)) (ξ (r n)) (δ (r n)) (r n).property.1
    (r n).property.2.1 (r n).property.2.2.1 (r n).property.2.2.2 n.property.2.2.2.2
  have hb (n : J) := nondegenerate_of_diagonal_positive (b n).toForm (hp n)
  have hchosenQuotient :=
    P.exists_form_on_selectedQuotient_of_compactMultiplicities hreal hC (T ∘ r) (fun n ↦ hfin (r n))
      C.ambient_isLinearlyReductive C.ambientConnected (f[E, HA]) a F.inclusion F.quotient
      F.injective hY ⟨g₀, hδocc₀⟩ (fun n ↦ haT (r n)) (fun n ↦ (hm n).1) (fun n ↦ (hm n).2)
      (fun n ↦ b (r n)) (fun n ↦ hb (r n)) (fun n ↦ hsimple (r n))
  obtain ⟨G, k, c, H, hk, hc, hcast, hH⟩ := hchosenQuotient
  have hcast' (n : J) : LinearMap.range (homTensorEvaluation (T n) ((ResK).obj (W))) ≤
      LinearMap.range (linearMap k) := by
    letI := hfin n
    letI : Projective (T n) := projective_of_full_compact (P.compactLiePair_full hC)
      C.ambient_isLinearlyReductive (T n)
    have hr : LinearMap.range (homTensorEvaluation (T n) ((ResK).obj (X))) ≤
        LinearMap.range (linearMap ((ResK).map k ≫ (ResK).map a)) := by
      apply (hgen (τ n) (ξ n) (δ n) n.property.1 n.property.2.1 n.property.2.2.1 n.property.2.2.2).trans
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨u, j, f, v⟩, rfl⟩
      have hmapPreimage := (haT (r j)).surjective f
      obtain ⟨f₀, hf₀⟩ := hmapPreimage
      have htensorPreimage := hcast j ⟨f₀ ⊗ₜ[ℂ] v, rfl⟩
      obtain ⟨w, hw⟩ := htensorPreimage
      let p := k ≫ a
      refine ⟨UniversalEnvelopingAlgebra.lift ℂ G.action u w, ?_⟩
      change linearMap p (UniversalEnvelopingAlgebra.lift ℂ G.action u w) =
        UniversalEnvelopingAlgebra.lift ℂ (X).action u (linearMap f v)
      exact (enveloping_action_natural (linearMap p) (morphism_intertwines p).1 u w).trans
        (congrArg (UniversalEnvelopingAlgebra.lift ℂ (X).action u)
          ((congrArg (linearMap a) hw).trans (LinearMap.congr_fun (congrArg linearMap hf₀) v)))
    have hl := (range_homTensorEvaluation_le_iff_surjective (T n)
      ((ResK).map k ≫ (ResK).map a)).mp hr
    apply (range_homTensorEvaluation_le_iff_surjective (T n) ((ResK).map k)).mpr
    intro u
    obtain ⟨v, hv⟩ := hl (u ≫ (ResK).map a)
    exact ⟨v, (haT n).injective ((Category.assoc v ((ResK).map k) ((ResK).map a)).trans hv)⟩
  have hlift (n : J) : (∃ j : (τ n).isotypic Z.coaction →ₗ[ℂ] F.source.V,
      (∀ v, linearMap F.inclusion (j v) ∈ LinearMap.range (linearMap (bottom))) ∧
      (∀ v, linearMap F.quotient (j v) ∈ (δ n).isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y).coaction) ∧
      ∀ v w, H.toForm (linearMap F.quotient (j v)) (linearMap F.quotient (j w)) =
        bZ.toForm (v : Z.V) (w : Z.V)) ∧
      Q.HasSelectedMultiplicityComparison hC hB Z hreal bZ F H (τ n) (δ n) := by
    letI := hfin n
    exact Q.exists_selectedQuotient_calibrated_lift_of_range_le_hc
      D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ C F k c H HA E₀ hE₀ E hE
      hZ hk hc hH (τ n) (ξ n) n.property.2.1 (δ n) n.property.2.2.2 (b n) (hp n)
      (hpair (T n) (hT n) (b n) (hb n) (hp n))
      ((Q.compactBottomLayer_mappedLeviTensor_range_le D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ Z hreal (T n) (b n) (hp n)).trans (hcast' n))
  have hH₀ : H.toForm ≠ 0 := by
    intro hz
    let Eₗ : FiniteCoalgebraDecomposition B := ⟨κ, inferInstance, S, hS, hSfin, j₀, hj₀⟩
    have hnd := C.inducingIsotypic_nondegenerate_of_dominantShift Z Eₗ bZ hZ τ₀ ξ₀ hτ₀ hdom₀
    letI := τ₀.action
    letI := Z.coaction
    obtain ⟨g, hg⟩ := hτocc₀
    have hvalue : ∃ v, g v ≠ 0 := by
      by_contra! h
      exact hg (LinearMap.ext h)
    obtain ⟨v, hv⟩ := hvalue
    let w : τ₀.isotypic Z.coaction := ⟨g v, le_iSup (fun f ↦ LinearMap.range f.toLinearMap) g
      ⟨v, rfl⟩⟩
    have hchosenLift := hlift n₀
    obtain ⟨j, _, _, hj⟩ := hchosenLift.1
    apply hv
    apply congrArg Subtype.val (hnd.1 w ?_)
    intro t
    exact (hj w t).symm.trans (LinearMap.congr_fun
      (LinearMap.congr_fun hz (linearMap F.quotient (j w))) (linearMap F.quotient (j t)))
  exact ⟨H, H.nondegenerate_of_irreducible_pair hC P.preservesBracket
    (show (ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y).IsIrreducible from hY) hH₀,
    fun τ ξ δ hτocc hτ hdom hδ ↦ hlift ⟨(τ, ξ, δ), hτocc, hτ, hdom, hδ⟩⟩


include D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ pA pO pL φ in
/-- If the selected realization retains the full multiplicities of the
matched compact types, all shifted Levi isotypic spaces have calibrated
bottom-layer lifts for a single invariant Hermitian form. -/
theorem exists_simultaneous_selectedQuotient_calibrated_lifts_hc
    {d : CompactWeightData P} (C : BottomLayerCartan d Q)
    (Y : Langlands.HarishChandra.HC.{u} ρX.pair)
    (hY : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y).IsIrreducible) (F : ABPTV.BottomLayerSubquotient Q Z Y)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (hZ : bZ.toForm.Nondegenerate)
    (hocc : ∃ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
      τ.Occurs Z.coaction ∧ C.IsLeviHighestWeight τ ξ ∧ C.compactDominant (ξ + C.noncompactShift) ∧
        d.IsHighestWeight δ (ξ + C.noncompactShift) ∧
        ∃ j : P.compactTypePairLift hC δ ⟶ (ResK).obj (ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y), j ≠ 0)
    (hfull : ∀ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
      τ.Occurs Z.coaction → C.IsLeviHighestWeight τ ξ → C.compactDominant (ξ + C.noncompactShift) →
      d.IsHighestWeight δ (ξ + C.noncompactShift) →
      Function.Surjective (fun j : P.compactTypePairLift hC δ ⟶ (ResK).obj F.source ↦
        j ≫ (ResK).map F.inclusion) ∧
      Function.Bijective (fun j : P.compactTypePairLift hC δ ⟶ (ResK).obj F.source ↦
        j ≫ (ResK).map F.quotient)) :
    ∃ H : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y).InvariantHermitianForm γP, H.toForm.Nondegenerate ∧
      ∀ (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀),
        τ.Occurs Z.coaction → C.IsLeviHighestWeight τ ξ → C.compactDominant (ξ + C.noncompactShift) →
        d.IsHighestWeight δ (ξ + C.noncompactShift) →
        (∃ j : τ.isotypic Z.coaction →ₗ[ℂ] F.source.V,
          (∀ v, linearMap F.inclusion (j v) ∈ LinearMap.range (linearMap (bottom))) ∧
          (∀ v, linearMap F.quotient (j v) ∈ δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX Y).coaction) ∧
          ∀ v w, H.toForm (linearMap F.quotient (j v)) (linearMap F.quotient (j w)) =
            bZ.toForm (v : Z.V) (w : Z.V)) ∧
          Q.HasSelectedMultiplicityComparison hC hB Z hreal bZ F H τ δ := by
  apply Q.exists_simultaneous_selectedQuotient_calibrated_lifts_of_generating_types_hc
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ C Y hY F param hχ hZ
    (fun _ ↦ True)
  · obtain ⟨τ, ξ, δ, hτocc, hτ, hdom, hδ, hj⟩ := hocc
    exact ⟨τ, ξ, δ, hτocc, hτ, hdom, hδ, trivial, hj⟩
  · exact fun τ ξ δ ho ht hd hδ _ ↦ hfull τ ξ δ ho ht hd hδ
  · intro τ ξ δ ho ht hd hδ
    rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | tmul f x =>
      refine Submodule.subset_span (R := ℂ) («M» := (X).V) ?_
      refine ⟨⟨1, ⟨(τ, ξ, δ), ho, ht, hd, hδ, trivial⟩, f, x⟩, ?_⟩
      change UniversalEnvelopingAlgebra.lift ℂ (X).action 1 (linearMap f x) = linearMap f x
      exact LinearMap.congr_fun (map_one (UniversalEnvelopingAlgebra.lift ℂ (X).action))
        (linearMap f x)

end
end ClassicalFPP.ProperThetaStableParabolic

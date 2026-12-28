import ClassicalFPP.ComparisonRadicalQuotient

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
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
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
local notation "bD" => Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB
  (CompactHecke.localUnit S hS (Singleton.singleton j₀))
  (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
  (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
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

local notation "I" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "W" => (BP).obj (I)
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

/-- For a compact type whose multiplicity is preserved by the
comparison and the selected realization, the signed pairing on the
corresponding Levi tensors descends to the irreducible quotient. -/
theorem exists_selectedQuotient_pairing_on_leviTensor
    {S₁ Y : Representations.{u} P.pairCoordinates} (i₁ : S₁ ⟶ (X)) (q₁ : S₁ ⟶ Y)
    (hi : Function.Injective (linearMap i₁)) (hY : Y.IsIrreducible)
    (hconn : ∀ a : ℂ ⊗[ℝ] A₀, a * a = a → a = 0 ∨ a = 1)
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀))
    (HA : (I).InvariantHermitianForm γQ)
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hmatch : ∀ Y : Representations.{u} Q.ambientPair,
      (ResK).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app Y)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
    (hp : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hs : letI := T.coaction; ∀ N : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) T.V, N = ⊥ ∨ N = ⊤)
    (hpair : Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E₀ bT hp)
    (hocc : ∃ j : T ⟶ (ResK).obj Y, j ≠ 0)
    (haT : Function.Bijective (fun j : T ⟶ (ResK).obj (W) ↦ j ≫ (ResK).map (a[E])))
    (hiT : Function.Surjective (fun j : T ⟶ (ResK).obj S₁ ↦ j ≫ (ResK).map i₁))
    (hqT : Function.Bijective (fun j : T ⟶ (ResK).obj S₁ ↦ j ≫ (ResK).map q₁))
    (hZ : bZ.toForm.Nondegenerate)
    (htensor : ∃ x : (M[T]) ⊗[ℂ] (QT[T]), (ev[T]) x ≠ 0) :
    ∃ H : Y.InvariantHermitianForm γP, H.toForm.Nondegenerate ∧
      ∃ j : (M[T]) ⊗[ℂ] (QT[T]) →ₗ[ℂ] S₁.V,
        Function.Injective ((linearMap q₁).comp j) ∧
        (∀ x, linearMap i₁ (j x) =
          Q.rightBottomLayerLeviTensorLift D hD hDfin S hS hSfin hC hB
            i₀ h₀ j₀ hj₀ Z T hreal bT hp E₀ x) ∧
        ∀ x y, H.toForm (linearMap q₁ (j x)) (linearMap q₁ (j y)) =
          ((Module.finrank ℂ (QT[T]) : ℂ) / (Module.finrank ℂ T.V : ℂ)) *
            (bS) ((ev[T]) x) ((ev[T]) y) := by
  let f := f[E, HA]
  let a := a[E]
  have hformQuotient :=
    P.exists_form_on_selectedQuotient_of_compactMultiplicity hreal hC T hred hconn f a i₁ q₁
      hi hY hocc haT hiT hqT bT (nondegenerate_of_diagonal_positive bT.toForm hp) hs
  obtain ⟨G, k, c, H, hk, hc, hcast, hH⟩ := hformQuotient
  have hFm := Q.compactBottomLayer_mappedLeviTensor_range_le D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z hreal T bT hp
  have htensorLift := Q.exists_selectedQuotient_leviTensorLift_of_range_le
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ k c i₁ q₁ H hconn
    HA E₀ hE₀ E hmatch T hT bT hp hpair hZ hk hc (hFm.trans hcast) hH
  obtain ⟨j, hj, hright, hform⟩ := htensorLift
  let r : ℂ := (Module.finrank ℂ (QT[T]) : ℂ) / (Module.finrank ℂ T.V : ℂ)
  have hnondeg := Q.compactBottomLayerCoefficientTensor_nondegenerate S hS hC hB j₀ hj₀
    Z T hreal φ bZ bT hp hconn hT hZ
  have hsimple := Q.compactType_nilradicalCoinvariants_simple_of_connected hC hB T hconn
    hT hreal bT hp
  letI : Nontrivial (QT[T]) := hsimple.1
  letI : Nontrivial T.V := hT.1
  have hr : r ≠ 0 := div_ne_zero
    (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) («M» := (QT[T]))).ne')
    (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) («M» := T.V)).ne')
  have hH₀ : H.toForm ≠ 0 := by
    intro hzero
    obtain ⟨x, hx⟩ := htensor
    have hx₀ : x ≠ 0 := fun hz ↦ hx ((congrArg (ev[T]) hz).trans (map_zero (ev[T])))
    apply hx₀
    apply hnondeg.1 x
    intro y
    have hz := LinearMap.congr_fun (LinearMap.congr_fun hzero (linearMap q₁ (j x)))
      (linearMap q₁ (j y))
    exact (mul_eq_zero.mp ((hform x y).symm.trans hz)).resolve_left hr
  exact ⟨H, H.nondegenerate_of_irreducible_pair hC P.preservesBracket hY hH₀,
    j, hj, hright, hform⟩

/-- The occurrence of a matched compact type in the selected quotient
supplies the nonzero coefficient needed for the descended Hermitian form.
The bottom-layer lift keeps its signed pairing on the full coefficient
tensor space. -/
theorem exists_selectedQuotient_pairing_of_shifted_highestWeight
    {d : CompactWeightData P} (C : BottomLayerCartan d Q)
    {S₁ Y : Representations.{u} P.pairCoordinates} (i₁ : S₁ ⟶ (X)) (q₁ : S₁ ⟶ Y)
    (hi : Function.Injective (linearMap i₁)) (hY : Y.IsIrreducible)
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀))
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hτ : τ.Occurs Z.coaction)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : d.h, T.action (A : P.k) v = (ξ + C.noncompactShift) A • v)
    (hpos : ∀ Y : positiveRootSubalgebra d.h d.positiveElement, T.action (Y : P.k) v = 0)
    (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
    (hp : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hs : letI := T.coaction; ∀ N : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) T.V, N = ⊥ ∨ N = ⊤)
    (hocc : ∃ j : T ⟶ (ResK).obj Y, j ≠ 0)
    (hiT : Function.Surjective (fun j : T ⟶ (ResK).obj S₁ ↦ j ≫ (ResK).map i₁))
    (hqT : Function.Bijective (fun j : T ⟶ (ResK).obj S₁ ↦ j ≫ (ResK).map q₁))
    (hZ : bZ.toForm.Nondegenerate) :
    ∃ (E₀ : BK ≅ RK) (H : Y.InvariantHermitianForm γP), H.toForm.Nondegenerate ∧
      ∃ j : (M[T]) ⊗[ℂ] (QT[T]) →ₗ[ℂ] S₁.V,
        Function.Injective ((linearMap q₁).comp j) ∧
        (∀ x, linearMap i₁ (j x) =
          Q.rightBottomLayerLeviTensorLift D hD hDfin S hS hSfin hC hB
            i₀ h₀ j₀ hj₀ Z T hreal bT hp E₀ x) ∧
        ∀ x y, H.toForm (linearMap q₁ (j x)) (linearMap q₁ (j y)) =
          ((Module.finrank ℂ (QT[T]) : ℂ) / (Module.finrank ℂ T.V : ℂ)) *
            (bS) ((ev[T]) x) ((ev[T]) y) := by
  have hpairingChoice := Q.exists_normalizedBottomLayerQuotientLeviPairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ
  obtain ⟨HA, hHA⟩ := hpairingChoice
  have hcompactChoice := hHA φ
  obtain ⟨E₀, hE₀, hpair⟩ := hcompactChoice
  let ε := Q.compactLeviOppositeDualDeterminant hC hB φ
  have hambientChoice := Q.exists_bernsteinZuckermanMiddle_ambientNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  obtain ⟨E, hE⟩ := hambientChoice
  have hbottomIdentities := Q.compactComparison_leftBottomLayer_identities
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal φ HA E₀ hE₀ E hE
  obtain ⟨hmap, _⟩ := hbottomIdentities
  let F := (linearCoyoneda ℂ _).obj (op T)
  let a := a[E]
  have hm : IsIso (F.map (m)) ∧ IsIso (F.map ((ResK).map a)) :=
    Q.comparison_compactHom_maps_isIso D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z C param hχ τ ξ hξ hτ T hT v hv hcart hpos ε E₀ a hmap
  letI := hm.1
  letI := hm.2
  have haT : Function.Bijective (fun j : T ⟶ (ResK).obj (W) ↦ j ≫ (ResK).map a) :=
    ⟨(ModuleCat.mono_iff_injective (F.map ((ResK).map a))).mp inferInstance,
      (ModuleCat.epi_iff_surjective (F.map ((ResK).map a))).mp inferInstance⟩
  have htensor : ∃ x : (M[T]) ⊗[ℂ] (QT[T]), (ev[T]) x ≠ 0 := by
    obtain ⟨r, hr⟩ := hocc
    have hliftR := hqT.surjective r
    obtain ⟨t, ht⟩ := hliftR
    have hliftT := haT.surjective (t ≫ (ResK).map i₁)
    obtain ⟨j, hj⟩ := hliftT
    have hliftJ := (ModuleCat.epi_iff_surjective (F.map (m))).mp inferInstance j
    obtain ⟨f, hf⟩ := hliftJ
    have hf₀ : f ≠ 0 := by
      intro hz
      change f ≫ m = j at hf
      have hj₀ : j = 0 := hf.symm.trans
        ((congrArg (fun v : T ⟶ (BK).obj (UM) ↦ v ≫ m) hz).trans Limits.zero_comp)
      letI : Mono ((ResK).map i₁) := mono_of_injective _ hi
      have ht₀ : t = 0 := (cancel_mono ((ResK).map i₁)).mp
        (hj.symm.trans (((congrArg (fun k ↦ k ≫ (ResK).map a) hj₀).trans
          Limits.zero_comp).trans Limits.zero_comp.symm))
      exact hr (ht.symm.trans
        ((congrArg (fun k ↦ k ≫ (ResK).map q₁) ht₀).trans Limits.zero_comp))
    let Φ := Q.compactBottomLayer_compactHomIsoLeviHom hC hB T Z
      S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ ℓB
      (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
      (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
    let g := Φ.hom f
    have hg : g ≠ 0 := fun hz ↦ hf₀ ((ModuleCat.mono_iff_injective Φ.hom).mp inferInstance
      (hz.trans (map_zero Φ.hom.hom).symm))
    have hg' : ∃ z, g z ≠ 0 := by
      by_contra! h
      exact hg (TauCeti.Comodule.Hom.ext h)
    obtain ⟨z, hz⟩ := hg'
    refine ⟨g ⊗ₜ[ℂ] z, ?_⟩
    change g z ≠ 0
    exact hz
  exact ⟨E₀, Q.exists_selectedQuotient_pairing_on_leviTensor
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ φ i₁ q₁ hi hY
    C.ambientConnected hred HA E₀ hE₀ E hE T hT bT hp hs
    (hpair T hT bT (nondegenerate_of_diagonal_positive bT.toForm hp) hp)
    hocc haT hiT hqT hZ htensor⟩

private theorem comparison_isotypic_range_le_of_image
    {B₁ g : Type u} [CommRing B₁] [HopfAlgebra ℂ B₁] [LieRing g] [LieAlgebra ℂ g]
    {P₁ : GKCoordinates B₁ g} [P₁.Presentation] {T U₁ W₁ Z₁ : Representations.{u} P₁} [Projective T]
    (k : U₁ ⟶ W₁) (a : W₁ ⟶ Z₁)
    (hi : Function.Injective (fun j : T ⟶ W₁ ↦ j ≫ a))
    (h : LinearMap.range (homTensorEvaluation T Z₁) ≤ LinearMap.range (linearMap (k ≫ a))) :
    LinearMap.range (homTensorEvaluation T W₁) ≤ LinearMap.range (linearMap k) := by
  let G := stableImage (morphism_intertwines (k ≫ a))
  let i : G.asGK ⟶ Z₁ := ofMap G.inclusion G.inclusion_intertwines
  let q := intertwinerToImage (k ≫ a)
  have hq : q ≫ i = k ≫ a := hom_ext rfl
  letI : Epi q := epi_of_surjective q (intertwinerToImage_surjective (k ≫ a))
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul j v =>
    have hja : (linearMap (j ≫ a)).range ≤ (linearMap i).range := by
      rintro _ ⟨w, rfl⟩
      have hw := h ⟨(j ≫ a) ⊗ₜ[ℂ] w, rfl⟩
      obtain ⟨z, hz⟩ := hw
      exact ⟨linearMap q z, (DFunLike.congr_fun (congrArg linearMap hq) z).trans hz⟩
    obtain ⟨l, hl⟩ := exists_factor_of_range_le i Subtype.val_injective (j ≫ a) hja
    obtain ⟨lifted, hm⟩ := Projective.factors l q
    have hj : lifted ≫ k = j := by
      apply hi
      change (lifted ≫ k) ≫ a = j ≫ a
      rw [Category.assoc, ← hq, ← Category.assoc, hm, hl]
    exact ⟨linearMap lifted v, DFunLike.congr_fun (congrArg linearMap hj) v⟩

end
end ClassicalFPP.ProperThetaStableParabolic

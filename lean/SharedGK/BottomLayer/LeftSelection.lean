import SharedGK.BottomLayer.PrescribedPullback
import SharedGK.BottomLayer.LeftBottomLayer
import SharedGK.LowestTypes.Correspondence
import ClassicalFPP.SelectedBottomLayerBoundaryGrading

/-! Selecting the constituent of left derived induction with prescribed lowest type. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "ha" => C.ambient_isLinearlyReductive
local notation "hb" => C.levi_isLinearlyReductive
local notation "H" => ambient P ha
local notation "J" => levi Q hb
local notation "R" => ambientPresentation P ha
local notation "L" => leviPresentation Q hb
local notation "𝓛" => leftInduction Q ha hb Q.degree
local notation "𝓡" => rightInduction Q ha hb Q.degree

local notation "Eₐ" => ambientBlocks ha P
local notation "Eₗ" => leviBlocks Q hb

local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "F" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC)
  (P.compactLiePair_adjoint hC)
local notation "𝓘" => Q.leftCohomologicalInduction (Eₐ).summand (Eₐ).internal (Eₐ).finite
  (Eₗ).summand (Eₗ).internal (Eₗ).finite Q.degree
local notation "e" => leftInductionIdentity Q ha hb Q.degree

theorem compact_range_of_square {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
    {P₀ : HarishChandraPair K g} {A B U₁ U₂ : GK.{0} P₀}
    (s : A ≅ B) (l : A ⟶ U₁) (r : B ⟶ U₂) (f : U₁ ⟶ U₂) (h : s.hom ≫ r = l ≫ f) :
    (LinearMap.range (GK.linear l)).map (GK.linear f) = LinearMap.range (GK.linear r) := by
  rw [← LinearMap.range_comp]
  change LinearMap.range (GK.linear (l ≫ f)) = _
  rw [← h]
  exact LinearMap.range_comp_of_range_eq_top (GK.linear r)
    (LinearMap.range_eq_top.mpr (GK.surjective s.hom))

local notation "T" => P.compactTypePairLift hC

/-- On the prescribed compact multiplicity space the comparison is an
isomorphism. On the entire compact bottom layer it has the indicated image. -/
def ComparesBottomLayers (Z : GK.{0} J) (δ : CompactType A₀) : Prop :=
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  letI := (Eₐ).decidable
  letI := (Eₗ).decidable
  ∃ f : 𝓘 Z ⟶ Q.rightCohomologicalInduction Q.degree Z,
    Function.Bijective (fun w : T δ ⟶ (F).obj (𝓘 Z) ↦ w ≫ (F).map f) ∧
    (LinearMap.range (GK.linear (leftCompactInclusion C Z))).map (GK.linear f) =
      LinearMap.range (GK.linear (Q.rightCohomologicalInductionBottomLayerMap hC Z hB))

private theorem mono_forward {𝒟 : Type*} [Category 𝒟] {U V W : 𝒟}
    (i : U ⟶ V) (b : V ≅ W) (hi : Mono i) : Mono (i ≫ b.hom) :=
  mono_comp _ _

private theorem mono_backward {𝒟 : Type*} [Category 𝒟] {U V W : 𝒟}
    (i : U ⟶ W) (b : V ≅ W) (hi : Mono i) : Mono (i ≫ b.inv) :=
  mono_comp _ _

private theorem recover {𝒟 : Type*} [Category 𝒟] {U V W : 𝒟} (i : U ⟶ W) (b : V ≅ W) :
    (i ≫ b.inv) ≫ b.hom = i := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A simple constituent containing the prescribed type occurs on either
side if it occurs on the other. Pullback preserves the entire image of the
compact layer. Passage to the image can only enlarge that subspace. -/
theorem ComparesBottomLayers.select (U : GK.{0} H) (Z : GK.{0} J) (δ : CompactType A₀)
    (h : ComparesBottomLayers C Z δ) (hs : Simple U)
    (ho : U.toJointRepresentation.ContainsType ((R).action δ.action)) :
    (∀ {S : GK.{0} H} (i : S ⟶ (𝓡).obj Z) (q : S ⟶ U), Mono i → Epi q →
      ∃ (N : GK.{0} H) (k : N ⟶ (𝓛).obj Z) (p : N ⟶ U),
        Mono k ∧ Epi p ∧ leftImageInQuotient C Z k p = imageInQuotient C Z i q) ∧
    (∀ {N : GK.{0} H} (k : N ⟶ (𝓛).obj Z) (p : N ⟶ U), Mono k → Epi p →
      ∃ (S : GK.{0} H) (i : S ⟶ (𝓡).obj Z) (q : S ⟶ U),
        Mono i ∧ Epi q ∧ leftImageInQuotient C Z k p ≤ imageInQuotient C Z i q) := by
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  letI := (Eₐ).decidable
  letI := (Eₗ).decidable
  let _ : FiniteDimensional ℂ (T δ).V := Module.Finite.equiv ULift.moduleEquiv.symm
  let _ : Projective (T δ) := projective_of_full_compact (P.compactLiePair_full hC) ha (T δ)
  obtain ⟨f, hf, hmap⟩ := h
  have lift := C.exists_compactLiftHom_of_occurs δ U
    ((δ.occurs_iff_containsType (P := P.pairCoordinates) U).mpr ho)
  have irred := (Representations.simple_iff (P := P.pairCoordinates) U).mpr ((GK.simple_iff U).mp hs)
  let b := (e).app Z
  let d := rightInductionIso Q ha hb Q.degree Z
  constructor
  · intro S i q hi hq
    obtain ⟨N, k, p, hk, hp, hIm⟩ := @prescribed_pullback
      _ _ _ _ _ _ _ _ _ P.pairCoordinates _ _ _ P.k.incl
      (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
      (T δ) _ _ _ U f irred lift hf.surjective S (i ≫ d.inv) q (mono_backward i d hi) hq
    refine ⟨N, k ≫ b.hom, p, mono_forward k b hk, hp, ?_⟩
    let V₀ := LinearMap.range (GK.linear (leftCompactInclusion C Z))
    have he := hIm V₀
    have hm := congrArg (fun V ↦
      Submodule.map (GK.linear q) (Submodule.comap (GK.linear (i ≫ d.inv)) V)) hmap
    have hr := (rightImageInQuotient_eq C Z q (i ≫ d.inv)).symm.trans
      (congrArg (fun j ↦ imageInQuotient C Z j q) (recover i d))
    exact (leftImageInQuotient_eq C Z p k).trans (he.trans (hm.trans hr))
  · intro N k p hk hp
    obtain ⟨S, i, q, hi, hq, hIm⟩ := @prescribed_image
      _ _ _ _ _ _ _ _ _ P.pairCoordinates _ _ _ P.k.incl
      (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
      (T δ) _ _ _ U f irred lift hf.injective N (k ≫ b.inv) p (mono_backward k b hk) hp
    refine ⟨S, i ≫ d.hom, q, mono_forward i d hi, hq, ?_⟩
    have eq := (congrArg (fun j ↦ leftImageInQuotient C Z j p) (recover k b)).symm.trans
      (leftImageInQuotient_eq C Z p (k ≫ b.inv))
    rw [eq, rightImageInQuotient_eq C Z q i, ← hmap]
    exact hIm _

/-- The lowest-type correspondence formulated using left derived induction. -/
def CorrespondsLeft (Y : HC.{0} H) (W : HC.{0} J) (μ a : C.Weight) : Prop :=
  Simple W ∧ ∃ (ξ : C.Weight) (lam : Module.Dual ℂ Q.C.h)
    (N : GK.{0} H) (k : N ⟶ (𝓛).obj W.obj) (p : N ⟶ Y.obj),
    Mono k ∧ Epi p ∧ WeightIdentities C Y W μ a ξ lam ∧
    LowestCorrespondence C Y W (leftImageInQuotient C W.obj k p)

private theorem enlarge (Y : HC.{0} H) (W : HC.{0} J) {I I' : Submodule ℂ Y.obj.V}
    (hi : I ≤ I') (h : LowestCorrespondence C Y W I) : LowestCorrespondence C Y W I' := by
  refine ⟨?_, h.2⟩
  intro τ ξ hτ
  obtain ⟨σ, hw, hl, j, hj, hm⟩ := h.1 τ ξ hτ
  exact ⟨σ, hw, hl, j, hj, fun v ↦ hi (hm v)⟩

/-- Lowest types, a single comparison of Hermitian forms, and uniqueness
of the constituent in normalized left derived induction. -/
def SelectedLeft (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight) : Prop :=
  ∃ W : HC.{0} J, Simple W ∧
    ∃ (ξ : C.Weight) (lam : Module.Dual ℂ Q.C.h) (N : GK.{0} H)
      (k : N ⟶ (𝓛).obj W.obj) (p : N ⟶ Y.obj),
      Mono k ∧ Epi p ∧ WeightIdentities C Y W μ a ξ lam ∧
      LowestCorrespondence C Y W (leftImageInQuotient C W.obj k p) ∧
      HermitianCorrespondence C Y W ∧
      SignatureInclusion C Y W μ ξ (leftImageInQuotient C W.obj k p) ∧
      (∀ W' : HC.{0} J, CorrespondsLeft C Y W' μ a → Nonempty (W ≅ W')) ∧
      ∀ U : GK.{0} H, Simple U → U.IsSubquotient ((𝓛).obj W.obj) →
        U.toJointRepresentation.ContainsType ((R).action δ.action) → Nonempty (Y.obj ≅ U)

/-- A comparison at the single prescribed weight suffices for all shifted
signature inequalities, since the images agree as subspaces of Y. -/
theorem selectedLeft_of_comparison (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Simple Y) (ho : Y.obj.toJointRepresentation.ContainsType ((R).action δ.action))
    (hw : D.IsHighestWeight δ μ) (h : Selected C Y δ μ a)
    (hc : ∀ (W : HC.{0} J) (lam : Module.Dual ℂ Q.C.h) (τ : LeviCompactType B) (ξ : C.Weight),
      HasLeviParameter C W.obj lam → IsLowestLevi C W.obj τ ξ →
      D.IsHighestWeight δ (ξ + C.noncompactShift) → ComparesBottomLayers C W.obj δ) :
    SelectedLeft C Y δ μ a := by
  obtain ⟨W, hW, ξ, lam, S, i, q, ⟨hi, hq, weights, types⟩, herm, sig, ui, us⟩ := h
  obtain ⟨τ, hτ⟩ := weights.1
  have hδ : D.IsHighestWeight δ (ξ + C.noncompactShift) := weights.2.2.1 ▸ hw
  have cmp := hc W lam τ ξ weights.2.2.2.1 hτ hδ
  obtain ⟨N, k, p, hk, hp, he⟩ :=
    (ComparesBottomLayers.select C Y.obj W.obj δ cmp ((HC.simple_iff Y).mp hs) ho).1 i q hi hq
  refine ⟨W, hW, ξ, lam, N, k, p, hk, hp, weights, ?_, herm, ?_, ?_, ?_⟩
  · rw [he]
    exact types
  · rw [he]
    exact sig
  · rintro W' ⟨hW', ξ', lam', M, k', p', hk', hp', weights', types'⟩
    obtain ⟨τ', hτ'⟩ := weights'.1
    have hδ' : D.IsHighestWeight δ (ξ' + C.noncompactShift) := weights'.2.2.1 ▸ hw
    have cmp' := hc W' lam' τ' ξ' weights'.2.2.2.1 hτ' hδ'
    obtain ⟨S', i', q', hi', hq', hincl⟩ :=
      (ComparesBottomLayers.select C Y.obj W'.obj δ cmp' ((HC.simple_iff Y).mp hs) ho).2
        k' p' hk' hp'
    exact ui W' ⟨hW', ξ', lam', S', i', q', hi', hq', weights', enlarge C Y W' hincl types'⟩
  · rintro U hu ⟨M, k', p', hk', hp'⟩ ht
    obtain ⟨S', i', q', hi', hq', _⟩ :=
      (ComparesBottomLayers.select C U W.obj δ cmp hu ht).2 k' p' hk' hp'
    exact us U hu ⟨S', i', q', hi', hq'⟩ ht

end ClassicalFPP.ABPTV

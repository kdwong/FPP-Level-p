import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.LeviHighestWeightComparison
import ClassicalFPP.SectionFourProductWeightCost
import ClassicalFPP.SectionFourGradedCompactRho
import ClassicalFPP.SectionFourContentTransformFactorNormalization
import ClassicalFPP.SectionFourContentTransformWitnessTypes
import ClassicalFPP.SectionFourContentTransformReversedLowest
import ClassicalFPP.SectionFourCoarseUnitaryNormalization

/-! Reciprocal normalization on actual chosen factors and every permitted reversal. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

private def unitaryNormalizationFormCast
    {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
    {Y : Representations P} {γ γ' : PairConjugation P}
    (h : γ = γ') (H : Y.InvariantHermitianForm γ') :
    Y.InvariantHermitianForm γ := h.symm ▸ H

private theorem unitaryNormalizationFormCast_toForm
    {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
    {Y : Representations P} {γ γ' : PairConjugation P}
    (h : γ = γ') (H : Y.InvariantHermitianForm γ') :
    (unitaryNormalizationFormCast h H).toForm = H.toForm := by
  cases h
  rfl

private theorem compact_occurs_of_surjective_intertwiner
    {A V : Type} [CommRing A] [HopfAlgebra ℂ A] [AddCommGroup V] [Module ℂ V]
    (τ σ : LeviCompactType A) (ρ : TauCeti.Comodule ℂ A V) (ho : σ.Occurs ρ) :
    letI := τ.action
    letI := σ.action
    ∀ u : Hom ℂ A (Fin τ.dim → ℂ) (Fin σ.dim → ℂ),
      Function.Surjective u → τ.Occurs ρ := by
  intro u hu
  letI : TauCeti.Comodule ℂ A (Fin τ.dim → ℂ) := τ.action
  letI : TauCeti.Comodule ℂ A (Fin σ.dim → ℂ) := σ.action
  letI : TauCeti.Comodule ℂ A V := ρ
  obtain ⟨g,hg⟩ := ho
  refine ⟨g.comp u, fun hz ↦ hg (LinearMap.ext fun x ↦ ?_)⟩
  obtain ⟨z,rfl⟩ := hu x
  exact LinearMap.congr_fun hz z

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x) (hs : F ∘ signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (contentTransformParabolic n μ hμ F hmono hodd hs))
  (X : HC.{0} (splitSymplecticPresentation n).pair)
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
  (a : ℝ) (ha : 0 < a)
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "Z" => I.selectedLevi h23
local notation "χ" => originalGradedCommonDeterminantCharacter n c
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "c₁" => c ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => c ∘ (Axes).symm ∘ Sum.inr
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)
local notation "Bfull" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Φ" => contentLocalProductComplexHopfEquiv c a ha
local notation "ζ" => contentTransformTwistedWeight n μ hμ F hmono hodd hs C
local notation "Factors" => ContentTransformSelectedLeviFactors n μ hμ F hmono hodd hs C X I h23 a ha

local notation "D" => originalNativeCompactWeightData n
local notation "κ" => parabolicCharacterWeight C (χ)
local notation "P₁" => originalGradedLeviPair (p + q) (c₁)
local notation "Γ₁" => originalGradedLeviPairConjugation (p + q) (c₁)

/-- The actual factor form in the prescribed unitary real form. -/
def contentTransformUnitaryFactorForm (S : Factors) (U : UnitarySignatureContext (P₁) p q)
    (hγ : U.conjugation = Γ₁) : S.Y.InvariantHermitianForm U.conjugation := unitaryNormalizationFormCast hγ S.HY

theorem contentTransformUnitaryFactorForm_toForm (S : Factors) (U : UnitarySignatureContext (P₁) p q)
    (hγ : U.conjugation = Γ₁) :
    (contentTransformUnitaryFactorForm n μ hμ F hmono hodd hs C X I h23 a ha S U hγ).toForm = S.HY.toForm := unitaryNormalizationFormCast_toForm hγ S.HY

private theorem contentTransform_unitary_local_cost
    (ξ : C.Weight) (ν : UnitaryWeight p q)
    (ht : ∀ i, originalNativeCompactWeightCoordinates n ξ (contentLevelIndex c a i) = (ν.top i : ℂ))
    (hb : ∀ j, originalNativeCompactWeightCoordinates n ξ (contentNegativeLevelIndex c a j) =
      -(ν.bottom j : ℂ)) :
    (D).weightForm (ξ + 2 • C.leviRhoCompact) (ξ + 2 • C.leviRhoCompact) =
      ν.cost + ∑ j : Fin r,
        (star (originalNativeCompactWeightCoordinates n (ξ + 2 • C.leviRhoCompact)
          ((Axes).symm (.inr j))) *
          originalNativeCompactWeightCoordinates n (ξ + 2 • C.leviRhoCompact)
            ((Axes).symm (.inr j))).re := by
  rw [originalNativeCompact_weightNorm_split (Axes)]
  congr 1
  rw [← finSumFinEquiv.sum_comp
    (fun i : Fin (p + q) ↦
      (star (originalNativeCompactWeightCoordinates n (ξ + 2 • C.leviRhoCompact)
        ((Axes).symm (.inl i))) *
        originalNativeCompactWeightCoordinates n (ξ + 2 • C.leviRhoCompact)
          ((Axes).symm (.inl i))).re)]
  rw [Fintype.sum_sum_type]
  unfold UnitaryWeight.cost
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [contentLocalProductAxes_top]
    have hρ := originalAdaptedCartan_leviRhoCompact_level_coordinates n μ hμ c hs
      (originalContentTransform_adapted n μ hμ F hmono hodd) C a i
    simp only [map_add, Pi.add_apply, ht, hρ]
    simp only [Complex.star_def, Complex.mul_re, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.natCast_re, Complex.one_re, Complex.conj_re,
      Complex.conj_im, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.natCast_im,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im,
      zero_mul, mul_zero, add_zero, sub_zero, neg_zero]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    rw [contentLocalProductAxes_bottom]
    have hρ := originalAdaptedCartan_leviRhoCompact_negative_coordinates n μ hμ c hs
      (originalContentTransform_adapted n μ hμ F hmono hodd) C a j
    simp only [map_add, Pi.add_apply, hb, hρ]
    simp only [Complex.star_def, Complex.mul_re, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.natCast_re, Complex.one_re, Complex.neg_re, Complex.conj_re,
      Complex.conj_im, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.natCast_im,
      Complex.one_im, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im,
      zero_mul, mul_zero, add_zero, sub_zero, neg_zero]
    ring

/-- The prescribed local lowest compact type follows from the lowest type
of the selected Levi module. The same complementary compact type is
used in every norm comparison. No classification of the factor
Harish--Chandra module is involved. -/
theorem contentTransformSelectedLevi_prescribed_unitary_lowest
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) (S : Factors)
    (U : UnitarySignatureContext (P₁) p q)
    (hcompact : ∀ ν hν, (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight
      (U.compactType ν hν) ν)
    (hdom : (contentLocalTwistedWeight c a μ).IsDominantIntegral) :
    U.IsLowestOnModule S.Y (contentLocalTwistedWeight c a μ) := by
  let ν₀ := contentLocalTwistedWeight c a μ
  let τ := U.compactType ν₀ hdom
  let ε₁ := compactLeviRealPointHom (p + q) (c₁)
  let ε₂ := compactLeviRealPointHom r (c₂)
  let hε₁ := compactLeviRealPointHom_separating (p + q) (c₁)
  let hε₂ := compactLeviRealPointHom_separating r (c₂)
  obtain ⟨σ, hσ, w, hw⟩ := contentTransformSelectedLevi_prescribed_spectator
    n μ hμ F hmono hodd hs C X I h23 a ha hI S
  let θ₀ := characterTwistLeviType (χ).value (Z).lowestType
  have hbase := (contentTransformCommonTwist_lowest_iff n μ hμ F hmono hodd hs C
    (Z).inducing (Z).irreducible (Z).lowestType (Z).lowestWeight).mpr (Z).lowest
  let wμ : C.Weight := originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
  have hz : (Z).lowestWeight = wμ - C.noncompactShift :=
    eq_sub_iff_add_eq.mpr (hI.symm.trans (Z).weight_shift).symm
  have he : ζ μ = (Z).lowestWeight + κ := by
    change wμ - C.noncompactShift + κ = _
    rw [hz]
  have hmin : C.IsLeviLowest (T) θ₀ (ζ μ) := he.symm ▸ hbase
  obtain ⟨θ, hθ⟩ := exists_rationalProductCompactType ε₁ ε₂ hε₁ hε₂ τ σ
  let θL := originalContentLocalProductLeviType c a ha θ
  have hh : C.IsLeviHighestWeight θL (ζ μ) :=
    contentTransformUnitaryProduct_highest n μ hμ F hmono hodd hs C a ha μ ν₀ rfl
      (fun _ _ ↦ rfl) τ σ θ hθ (hcompact ν₀ hdom) w hw
  letI := θL.action
  letI := θ₀.action
  obtain ⟨f, hf⟩ := C.exists_rationalEquiv_of_same_leviHighestWeight θL.simple θ₀.simple
    (ζ μ) hh hmin.2.1
  have hθL : θL.Occurs (T).coaction := by
    let u : Hom ℂ Bfull (Fin θL.dim → ℂ) (Fin θ₀.dim → ℂ) := ⟨f.toLinearMap, hf⟩
    exact compact_occurs_of_surjective_intertwiner θL θ₀ (T).coaction hmin.1 u f.surjective
  let ρ := corestrictRationalComodule («C» := Bfull) («D» := Bprod)
    (Φ).toBialgHom.toCoalgHom (T).coaction
  have hoθ : θ.Occurs (productRationalTensor S.Y.coaction S.W.coaction) :=
    (compactType_occurs_bijective_rationalHom_iff _ ρ S.E S.E_bijective θ).mpr
      ((originalContentLocalProductLeviType_occurs c a ha θ (T).coaction).mp hθL)
  letI := productRationalTensor τ.action σ.action
  letI := θ.action
  obtain ⟨g, hg⟩ := hθ
  have hτ : τ.Occurs S.Y.coaction :=
    ((occurs_productRationalTensor_iff ε₁ ε₂ hε₁ hε₂ τ σ θ g hg
      S.Y.coaction S.W.coaction).mp hoθ).1
  refine ⟨hdom, hτ, ?_⟩
  intro ν hν ho
  let τ' := U.compactType ν hν
  obtain ⟨θ', hθ', ho'⟩ := originalContentLocalProductLeviType_occurs_of_factors c a ha
    S.Y.coaction S.W.coaction (T).coaction S.E S.E_bijective.1 τ' σ ho hσ
  let α := originalNativeCompactWeightCoordinates n (ζ μ) ∘ (Axes).symm ∘ Sum.inr
  let ξ := originalNativeCompactWeight n (Sum.elim (unitaryNativeWeightRow ν) α ∘ Axes)
  have hcoord (i : Fin n) : originalNativeCompactWeightCoordinates n ξ i =
      (Sum.elim (unitaryNativeWeightRow ν) α ∘ Axes) i :=
    congrFun (originalNativeCompactWeight_coordinates n _) i
  have ht (i : Fin p) : originalNativeCompactWeightCoordinates n ξ (contentLevelIndex c a i) =
      (ν.top i : ℂ) := by
    rw [← contentLocalProductAxes_top c a ha i, hcoord]
    simp [unitaryNativeWeightRow]
  have hb (j : Fin q) :
      originalNativeCompactWeightCoordinates n ξ (contentNegativeLevelIndex c a j) = -(ν.bottom j : ℂ) := by
    rw [← contentLocalProductAxes_bottom c a ha j, hcoord]
    simp [unitaryNativeWeightRow]
  have hr (j : Fin r) : originalNativeCompactWeightCoordinates n ξ ((Axes).symm (.inr j)) = α j := by
    rw [hcoord]
    simp
  let θ'L := originalContentLocalProductLeviType c a ha θ'
  have hh' : C.IsLeviHighestWeight θ'L ξ := by
    letI := productRationalTensor τ'.action σ.action
    letI := θ'.action
    obtain ⟨k, hk⟩ := hθ'
    letI : TauCeti.Comodule ℂ Bfull ((Fin τ'.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) :=
      corestrictRationalComodule («C» := Bprod) («D» := Bfull) (Φ).symm.toBialgHom.toCoalgHom
        (productRationalTensor τ'.action σ.action)
    letI : TauCeti.Comodule ℂ Bfull (Fin θ'.dim → ℂ) :=
      corestrictRationalComodule («C» := Bprod) («D» := Bfull) (Φ).symm.toBialgHom.toCoalgHom θ'.action
    exact originalAdaptedCartan_contentLocal_unitary_highest n μ hμ c hs
      (originalContentTransform_adapted n μ hμ F hmono hodd) C a ha τ' σ θ'L ξ ν α
      (hcompact ν hν) ht hb hr w hw k.toLinearMap hk.1
      (corestrictHom (Φ).symm.toBialgHom.toCoalgHom k).map_coact
  have hc₀ := contentTransform_unitary_local_cost n μ hμ F hmono hodd hs C a ha (ζ μ) ν₀
    (contentTransformTwistedWeight_top_coordinate n μ hμ F hmono hodd hs C a ha μ)
    (contentTransformTwistedWeight_bottom_coordinate n μ hμ F hmono hodd hs C a ha μ)
  have hc₁ := contentTransform_unitary_local_cost n μ hμ F hmono hodd hs C a ha ξ ν ht hb
  have hle := hmin.2.2 θ'L ξ ho' hh'
  rw [hc₀, hc₁] at hle
  simp only [map_add, Pi.add_apply, hr, α, Function.comp_apply] at hle
  exact (add_le_add_iff_right _).mp hle

set_option allowUnsafeReducibility true in
attribute [local reducible] LeviTensorFactors.realScale

set_option Elab.async false in
set_option maxHeartbeats 7200000 in
/-- Ambient first-level positivity gives one reciprocal normalization
of the actual unitary factor and its fixed spectator. The resulting
unitary form is positive on the prescribed lowest type and on every
permitted reversed prescribed type, and the original product form is
unchanged. Occurrences and full-Levi minima are consequences. -/
theorem contentTransformSelectedLevi_unitary_positive_normalization
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation n) (D) X, v ≠ 0 → 0 < (H.toForm v v).re)
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
    (S : Factors) (U : UnitarySignatureContext (P₁) p q) (hγ : U.conjugation = Γ₁)
    (hcompact : ∀ η hη, (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight
      (U.compactType η hη) η)
    (M : UnitaryMatrixCoordinates U) (hM : M.RealizesBlockData)
    (hrev : U.ParallelogramReversalStatement)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (e : U.representation d ≅ S.Y) :
    ∃ (scale : ℝ) (hscale : scale ≠ 0), (scale = 1 ∨ scale = -1) ∧
      let Spos := S.realScale scale hscale
      let HY := contentTransformUnitaryFactorForm n μ hμ F hmono hodd hs C X I h23 a ha Spos U hγ
      TensorFormIdentity S.E S.b.toForm Spos.HY.toForm Spos.HW.toForm ∧
        UnitaryPrescribedLowestPositivity U S.Y HY d := by
  refine Exists.elim (contentTransformSelectedLevi_prescribed_spectator n μ hμ F hmono hodd hs C X I h23 a ha hI S)
    fun σ hspec ↦ ?_
  have hσ := hspec.1
  refine Exists.elim hspec.2 fun w hw ↦ ?_
  refine Exists.elim (contentTransformFactors_normalize_lowest_products n μ hμ F hmono hodd hs C X I h23 a ha H hH hpos S σ hσ)
    fun scale hnormalized ↦ ?_
  refine Exists.elim hnormalized fun hscale hscaled ↦ ?_
  have hpositive := hscaled.2
  let Spos := S.realScale scale hscale
  let HY := contentTransformUnitaryFactorForm n μ hμ F hmono hodd hs C X I h23 a ha Spos U hγ
  have hform : HY.toForm = Spos.HY.toForm :=
    contentTransformUnitaryFactorForm_toForm n μ hμ F hmono hodd hs C X I h23 a ha Spos U hγ
  have hnd₀ := Representations.InvariantHermitianForm.pair_nondegenerate_of_irreducible
    (compactLeviRealPointHom (p + q) (c₁)) (compactLeviRealPointHom_separating (p + q) (c₁))
    (fun k ↦ compactLeviRealPointHom_fixed (p + q) (c₁) k)
    Spos.HY Spos.Y_irreducible Spos.HY_ne_zero
  have hnd : HY.toForm.Nondegenerate := Eq.mpr (congrArg (fun B : S.Y.V →ₗ⋆[ℂ] S.Y.V →ₗ[ℂ] ℂ ↦ B.Nondegenerate) hform) hnd₀
  refine Exists.elim ((U.isLowestOnModule_pairIso_iff e d.lowestWeight).mp ((hM d hd).1)) fun hκ hlow ↦ ?_
  have hτ := hlow.1
  refine Exists.elim (contentTransformUnitary_type_occurrence n μ hμ F hmono hodd hs C a ha S.Y S.W
    (T).coaction S.E S.E_bijective μ d.lowestWeight hlocal (fun _ _ ↦ rfl)
    (U.compactType d.lowestWeight hκ) (hcompact _ hκ) hτ σ hσ w hw) fun θ htype ↦ ?_
  have hanchor := (contentTransformCommonTwist_lowest_iff n μ hμ F hmono hodd hs C
    (Z).inducing (Z).irreducible (Z).lowestType (Z).lowestWeight).mpr (Z).lowest
  let wμ : C.Weight := originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
  have hz : (Z).lowestWeight = wμ - C.noncompactShift :=
    eq_sub_iff_add_eq.mpr (hI.symm.trans (Z).weight_shift).symm
  have he : ζ μ = (Z).lowestWeight + κ := by
    change wμ - C.noncompactShift + κ = _
    rw [hz]
  have hanchor' : C.IsLeviLowest (T)
      (characterTwistLeviType (χ).value (Z).lowestType) (ζ μ) :=
    Eq.mpr (congrArg (fun ξ : C.Weight ↦ C.IsLeviLowest (T)
      (characterTwistLeviType (χ).value (Z).lowestType) ξ) he) hanchor
  have hmin : C.IsLeviLowest (T) (originalContentLocalProductLeviType c a ha θ) (ζ μ) :=
    ⟨htype.2.1, htype.2.2, hanchor'.2.2⟩
  have hbase : U.PositiveOnModule S.Y HY d.lowestWeight := by
    refine ⟨hκ, hτ, ?_⟩
    intro y hy hne
    exact Eq.mpr (congrArg (fun B : S.Y.V →ₗ⋆[ℂ] S.Y.V →ₗ[ℂ] ℂ ↦ 0 < (B y y).re) hform)
      (hpositive μ hμ _ θ htype.1 hmin y hy hne)
  refine ⟨scale, hscale, hscaled.1, Spos.E_form, hnd, hbase, ?_⟩
  intro k hk hx
  refine Exists.elim (U.actualModule_permitted_reversal S.Y HY M hM hrev d k hd hk hx e)
    fun f hrevType ↦ ?_
  refine Exists.elim hrevType.1 fun hκ' hlow' ↦ ?_
  have hτ' := hlow'.1
  let ν := contentLocalReversedRow c a d k μ
  have hlocal' : contentLocalTwistedWeight c a ν = (d.reversed k).lowestWeight :=
    contentLocalReversedRow_twistedWeight c a d k ha μ hlocal
  have hout : ∀ i, |c i| ≠ a → ν i = μ i := by
    intro i hi
    apply contentLocalReversedRow_outside_level c a d k μ i
    · exact fun h ↦ hi ((congrArg abs h).trans (abs_of_pos ha))
    · exact fun h ↦ hi (by simpa only [abs_neg, abs_of_pos ha] using congrArg abs h)
  refine Exists.elim (contentTransformUnitary_type_occurrence n μ hμ F hmono hodd hs C a ha S.Y S.W
    (T).coaction S.E S.E_bijective ν (d.reversed k).lowestWeight hlocal' hout
    (U.compactType (d.reversed k).lowestWeight hκ') (hcompact _ hκ') hτ' σ hσ w hw) fun θ' htype' ↦ ?_
  have hminRev := contentTransformSelectedLevi_reversed_lowest_of_occurrence
    n μ hμ F hmono hodd hs C X I h23 hI a ha d k hd hk hlocal
      (originalContentLocalProductLeviType c a ha θ') htype'.2.1 htype'.2.2
  have hp' : U.PositiveOnModule S.Y HY (d.reversed k).lowestWeight := by
    refine ⟨hκ', hτ', ?_⟩
    intro y hy hne
    exact Eq.mpr (congrArg (fun B : S.Y.V →ₗ⋆[ℂ] S.Y.V →ₗ[ℂ] ℂ ↦ 0 < (B y y).re) hform)
      (hpositive ν hminRev.2.2.2 _ θ' htype'.1 hminRev.1 y hy hne)
  exact ⟨f, hrevType.2.1.mpr hp'⟩

end ClassicalFPP.SectionFour

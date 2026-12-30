import AlgebraicFPP.Symplectic.LowestForType
import AlgebraicFPP.Symplectic.Form
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourProposition45Transfer
import ClassicalFPP.SectionFourCentralCutSelectedLowest
import ClassicalFPP.SectionFourZeroLeviForm
import ClassicalFPP.SectionFourPairConjugationTransport
import ClassicalFPP.SectionFourCentralDualCompactTypes

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false
set_option cleanup.letToHave false

open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.SectionThree
open scoped TensorProduct ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

section TransportSigns

section GKCoordinates

variable {D g : Type} [CommRing D] [HopfAlgebra ℝ D] [LieRing g] [LieAlgebra ℂ g]
  (P : GKCoordinates (ℂ ⊗[ℝ] D) g) [P.Presentation] (γ : PairConjugation P)

private abbrev pairResidualSigns (Y : Representations.{0} P) (δ τ : CompactType D) : Prop :=
  ∃ F : Y.InvariantHermitianForm γ, F.toForm.Nondegenerate ∧
    (∃ u : δ.isotypic Y.coaction, 0 < (F.toForm u u).re) ∧
    ∃ v : τ.isotypic Y.coaction, (F.toForm v v).re < 0

/-- A real automorphism of an algebraic pair preserves the two isotypic
subspaces and the values of the form on them. -/
private theorem pairResidualSigns_transport_iff
    (φ : (ℂ ⊗[ℝ] D) ≃ₐc[ℂ] (ℂ ⊗[ℝ] D)) (j : g ≃ₗ⁅ℂ⁆ g)
    (hinc : ∀ z, j (P.inclusion z) = P.inclusion (coordinateTangentMap φ.toBialgHom z))
    (hadj : ∀ (k : (ℂ ⊗[ℝ] D) →ₐ[ℂ] ℂ) z,
      j (atPoint k P.adjoint z) = atPoint (k.comp φ.toBialgHom.toAlgHom) P.adjoint (j z))
    (hκ : ∀ z, j (γ.lie z) = γ.lie (j z))
    (hφ : ∀ x, φ (γ.coordinate.equiv x) = γ.coordinate.equiv (φ x))
    (hD : AlgebraicPointsSeparate (ℂ ⊗[ℝ] D)) (Y : Representations.{0} P) (δ τ : CompactType D) :
    pairResidualSigns P γ Y δ τ ↔ pairResidualSigns P γ
      (pairCoordinateTransport P P φ.toBialgHom j.toLieHom hinc hadj hD Y)
      (corestrictCompactType φ.toBialgHom.toCoalgHom φ.injective δ)
      (corestrictCompactType φ.toBialgHom.toCoalgHom φ.injective τ) := by
  let Y' := pairCoordinateTransport P P φ.toBialgHom j.toLieHom hinc hadj hD Y
  have hmem (θ : CompactType D) :
      (corestrictCompactType φ.toBialgHom.toCoalgHom φ.injective θ).isotypic Y'.coaction =
        θ.isotypic Y.coaction := by
    dsimp only [Y']
    rw [pairCoordinateTransport_coaction]
    exact compactType_isotypic_corestrict_eq φ.toBialgHom.toCoalgHom φ.injective θ Y.coaction
  constructor
  · rintro ⟨F, hF, ⟨u, hu⟩, v, hv⟩
    obtain ⟨G, hG⟩ := exists_pairCoordinateTransport_form P P φ.toBialgHom j.toLieHom j.injective
      γ γ.coordinate γ.lie hκ hφ hinc hadj hD Y F
    change Y'.InvariantHermitianForm γ at G
    have hU : u.val ∈ (corestrictCompactType φ.toBialgHom.toCoalgHom φ.injective δ).isotypic
        Y'.coaction := by
      rw [hmem δ]
      exact u.property
    have hV : v.val ∈ (corestrictCompactType φ.toBialgHom.toCoalgHom φ.injective τ).isotypic
        Y'.coaction := by
      rw [hmem τ]
      exact v.property
    refine ⟨G, ?_, ⟨⟨u.val, hU⟩, ?_⟩, ⟨v.val, hV⟩, ?_⟩
    · rwa [hG]
    · change 0 < (G.toForm u.val u.val).re
      rwa [hG]
    · change (G.toForm v.val v.val).re < 0
      rwa [hG]
  · rintro ⟨G, hG, ⟨u, hu⟩, v, hv⟩
    let F : Y.InvariantHermitianForm γ :=
      { toForm := G.toForm
        hermitian := G.hermitian
        lieInvariant := by
          intro z x y
          have h := G.lieInvariant (j.symm z) x y
          change G.toForm (Y.action (j (j.symm z)) x) y =
            G.toForm x (-Y.action (j (γ.lie (j.symm z))) y) at h
          rw [hκ, j.apply_symm_apply] at h
          exact h
        compactInvariant := by
          intro k x y
          let q := toConv (k.ofConv.comp φ.symm.toAlgEquiv.toAlgHom)
          have hq : q.ofConv.comp φ.toBialgHom.toAlgHom = k.ofConv :=
            AlgHom.ext fun a ↦ congrArg k.ofConv (φ.symm_apply_apply a)
          have hp := coordinatePoint_pull_conjugation φ.toBialgHom γ.coordinate γ.coordinate hφ q
          rw [hq, WithConv.toConv_ofConv] at hp
          have hc : (γ.coordinate.point q).ofConv.comp φ.toBialgHom.toAlgHom =
              (γ.coordinate.point k).ofConv := (congrArg WithConv.ofConv hp).symm
          have h := G.compactInvariant q x y
          rw [pairCoordinateTransport_coaction] at h
          have hx := (pairCoordinate_corestrict_atPoint φ.toBialgHom Y.coaction
            (γ.coordinate.point q).ofConv x).trans
            (congrArg (fun a ↦ atPoint a Y.coaction x) hc)
          have hy := (pairCoordinate_corestrict_atPoint φ.toBialgHom Y.coaction q.ofConv y).trans
            (congrArg (fun a ↦ atPoint a Y.coaction y) hq)
          exact (congrArg₂ (fun u v : Y.V ↦ G.toForm u v) hx.symm hy.symm).trans h }
    have hu₁ : u.val ∈ δ.isotypic Y.coaction := by
      rw [← hmem δ]
      exact u.property
    have hv₁ : v.val ∈ τ.isotypic Y.coaction := by
      rw [← hmem τ]
      exact v.property
    exact ⟨F, hG, ⟨⟨u.val, hu₁⟩, hu⟩, ⟨v.val, hv₁⟩, hv⟩

end GKCoordinates

variable {t : ℕ}
local notation "A" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra t)
local notation "P" => (originalSymplecticCartanPair t).pairCoordinates
local notation "Γ" => originalSymplecticPairConjugation t

/-- Transport both signs of a central quotient by the same real
algebraic-pair automorphism. This uses the full rational compact
isotypic spaces, and the original form values are preserved. -/
theorem MovingSignResidualSigns.of_pairCoordinateTransport
    (φ : A ≃ₐc[ℂ] A)
    (j : (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin t) ℝ) ≃ₗ⁅ℂ⁆
      (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin t) ℝ))
    (hinc : ∀ D : AlgebraicGroupLieAlgebra ℂ A,
      j ((P).inclusion D) = (P).inclusion (coordinateTangentMap φ.toBialgHom D))
    (hadj : ∀ (k : A →ₐ[ℂ] ℂ) z,
      j (atPoint k (P).adjoint z) = atPoint (k.comp φ.toAlgEquiv.toAlgHom) (P).adjoint (j z))
    (hκ : ∀ z, j ((Γ).lie z) = (Γ).lie (j z))
    (hφ : ∀ x, φ ((Γ).coordinate.equiv x) = (Γ).coordinate.equiv (φ x))
    {Y : Representations.{0} P} {δ τ : CompactType (compactSymplecticCoordinateAlgebra t)}
    (h : MovingSignResidualSigns Y δ τ) :
    MovingSignResidualSigns
      (pairCoordinateTransport P P φ.toBialgHom j.toLieHom hinc hadj
        (compactCoordinateAlgebraicPointsSeparate t) Y)
      (corestrictCompactType φ.toBialgHom.toCoalgHom φ.injective δ)
      (corestrictCompactType φ.toBialgHom.toCoalgHom φ.injective τ) :=
  (pairResidualSigns_transport_iff P Γ φ j hinc hadj hκ hφ
    (compactCoordinateAlgebraicPointsSeparate t) Y δ τ).mp h

/-- The signs on the reflected quotient pull back to the specified
types of the original quotient. The vector space and the diagonal
values of the invariant form are identical. -/
theorem centralDual_reflectedSigns
    {Y : Representations.{0} P} {δ τ : CompactType (compactSymplecticCoordinateAlgebra t)}
    (h : MovingSignResidualSigns ((centralDualFunctor t).obj Y)
      (centralDualCompactType δ) (centralDualCompactType τ)) :
    MovingSignResidualSigns Y δ τ :=
  (pairResidualSigns_transport_iff P Γ (centralDualCompactCoordinate t) (centralDualLie t)
    (centralDualPair_inclusion t) (centralDualPair_adjoint t) (centralDualLie_conjugation t)
    (centralDualCompactCoordinate_conjugation t) (compactCoordinateAlgebraicPointsSeparate t)
    Y δ τ).mpr h

end TransportSigns

private theorem centralCut_shift_coordinates {t : ℕ} {W : Type}
    [AddCommGroup W] [Module ℂ W] (f : W →ₗ[ℂ] (Fin t → ℂ)) (χ x y : W)
    {u v : Fin t → ℂ} (hx : f x = u) (hy : f y = v) (i : Fin t) :
    f (χ + (x - y)) i = f χ i + (u i - v i) := by
  rw [map_add, map_sub, hx, hy, Pi.add_apply, Pi.sub_apply]

private theorem centralCut_opposite_scaled {a b d x y : ℝ}
    (ha : a ≠ 0) (hb : b = a * x) (hd : d = a * y) (h : x * y < 0) :
    b * d < 0 := by
  rw [hb, hd, mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr ha) h

/-- The given tensor intertwiner remains injective and equivariant
after restriction along the inverse coordinate isomorphism. -/
private theorem centralCut_product_intertwiner {A₁ A₂ B : Type}
    [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
    [CommRing B] [HopfAlgebra ℂ B]
    (φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))
    (τ : CompactType A₁) (σ : CompactType A₂) (π : CompactType (A₁ ⊗[ℝ] A₂))
    (hπ : IsRationalProductCompactType τ σ π) :
    ∃ F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin (productLeviCompactType φ π).dim → ℂ),
      Function.Injective F ∧ (TensorProduct.map F LinearMap.id).comp
        (transportedProductRationalTensor τ.action σ.action φ.symm.toBialgHom).coact =
          (productLeviCompactType φ π).action.coact.comp F := by
  obtain ⟨F, hF⟩ := hπ
  letI := productRationalTensor τ.action σ.action
  letI := π.action
  letI := transportedProductRationalTensor τ.action σ.action φ.symm.toBialgHom
  letI := corestrictRationalComodule φ.symm.toBialgHom.toCoalgHom π.action
  exact ⟨F.toLinearMap, hF.1, (corestrictHom (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (D := B)
    φ.symm.toBialgHom.toCoalgHom F).map_coact⟩

section OrderedProduct

variable {t p q : ℕ} (weight : Fin t → ℤ) (hweight : Antitone weight)
  (d : Fin t → ℝ) (hd : d ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan t).root,
    (originalLowestPositiveCartan t weight hweight).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter t d)).re)
  (C : BottomLayerCartan (originalNativeCompactWeightData t)
    (originalAdaptedGradingParabolic t weight hweight d hd hadapt))
  (e : Fin t ≃ Fin p ⊕ Fin q)

local notation "d₁" => d ∘ e.symm ∘ Sum.inl
local notation "d₂" => d ∘ e.symm ∘ Sum.inr
local notation "A₁" => compactLeviCoordinateAlgebra p d₁
local notation "A₂" => compactLeviCoordinateAlgebra q d₂

set_option maxHeartbeats 750000 in
private theorem centralCut_ordered_product_highest
    (φ : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra t d) ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))
    (hφ : originalCompactProductMatrixComparison t d e φ)
    (hl : Monotone (fun i : Fin p ↦ e.symm (.inl i)))
    (hr : Monotone (fun j : Fin q ↦ e.symm (.inr j)))
    (τ : CompactType A₁) (σ : CompactType A₂) (π : CompactType (A₁ ⊗[ℝ] A₂))
    (hπ : IsRationalProductCompactType τ σ π)
    (ξ : C.Weight) (α : Fin p → ℂ) (β : Fin q → ℂ)
    (hα : ∀ i, originalNativeCompactWeightCoordinates t ξ (e.symm (.inl i)) = α i)
    (hβ : ∀ j, originalNativeCompactWeightCoordinates t ξ (e.symm (.inr j)) = β j)
    (hx : ∃ x, OriginalNativeMatrixHighestVector d₁ τ.action α x)
    (hy : ∃ y, OriginalNativeMatrixHighestVector d₂ σ.action β y) :
    C.IsLeviHighestWeight (productLeviCompactType φ π) ξ := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  obtain ⟨F, hF, hco⟩ := centralCut_product_intertwiner φ τ σ π hπ
  refine originalAdaptedCartan_product_highest t weight hweight d hd hadapt C
    (p := p) (q := 0) (r := q) e φ.symm.toBialgHom ?_ ?_ hr
    (originalCompactProductLeftCoordinate_nativeTangent t d e φ hφ)
    (originalCompactProductRightCoordinate_nativeTangent t d e φ hφ)
    τ σ (productLeviCompactType φ π) ξ α β hα hβ x y ?_ hy F hF hco
  · intro i j hij
    change e.symm (.inl i) ≤ e.symm (.inl j)
    exact hl hij
  · intro i
    exact Fin.elim0 i
  · exact ⟨hx.1, hx.2.1, fun z htop _ ↦ hx.2.2 z (fun i j hij ↦ htop i j hij)⟩

end OrderedProduct

variable {m : ℕ}
local notation "n" => m + 1
variable (μ : Fin (m + 1) → ℤ) (hμ : Antitone μ)
  (hc : centralContentValue ∘ signedContent μ ≠ 0)
local notation "c" => centralContentValue ∘ signedContent μ
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "a" => zeroContentProductAxes c
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "dₑ" => c ∘ (a).symm ∘ Sum.inl
local notation "d₀" => c ∘ (a).symm ∘ Sum.inr
local notation "h₀" => zeroContentProductAxes_zero_grading c
local notation "Aₑ" => compactLeviCoordinateAlgebra k dₑ
local notation "A₀" => compactLeviCoordinateAlgebra r d₀
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "Φ" => zeroContentProductComplexHopfEquiv c
local notation "Ψ" => zeroGradeCoordinateEquiv d₀ h₀
local notation "C" => centralContentBottomLayerCartan n μ hμ hc
local notation "D₀" => originalNativeCompactWeightData r
local notation "ω" => originalNativeCompactWeight n
local notation "ω₀" => originalNativeCompactWeight r
local notation "εₑ" => compactLeviRealPointHom k dₑ
local notation "ε₀" => compactLeviRealPointHom r d₀
local notation "hεₑ" => compactLeviRealPointHom_separating k dₑ
local notation "hε₀" => compactLeviRealPointHom_separating r d₀

variable {X : HC.{0} (splitSymplecticPresentation (m + 1)).pair}
  (δa : CompactType (compactSymplecticCoordinateAlgebra (m + 1))) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (m + 1)) X).IsIrreducible)
  (hδa : (originalNativeCompactWeightData (m + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (m + 1)) X).coaction δa)
  (hμa : (originalNativeCompactWeightData (m + 1)).IsHighestWeight δa
    (originalNativeCompactWeight (m + 1) (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (m + 1)))

local notation "I" => centralContentBottomLayerInput n μ hμ hc X δa hX hδa hμa
local notation "Z" => (I).selectedLevi h23
variable (S : CentralContentSelectedFactors μ hμ hc
  ((centralContentBottomLayerInput (m + 1) μ hμ hc X δa hX hδa hμa).selectedLevi h23))
local notation "Y" => zeroGradeObject d₀ h₀ S.W S.W_harishChandra
local notation "θ₀" => (⟨(Z).lowestType.dim, (Z).lowestType.action, (Z).lowestType.simple⟩ :
  CompactType (compactLeviCoordinateAlgebra n c))

include hμ in
private theorem centralCut_zero_axis (i : Fin r) :
    (a).symm (.inr i) = centralIndex μ (Fin.cast (centralContentValue_zero_card μ) i) := by
  refine (zeroContentProductAxes_zero c i).trans ?_
  simpa only [Fin.cast_cast, Fin.cast_eq_self] using
    centralContentValue_zero_axis μ hμ (Fin.cast (centralContentValue_zero_card μ) i)

include hμ in
private theorem centralCut_restrict_weight (f : Fin n → ℂ)
    (hf : ∀ j : Fin (centralRank μ), f (centralIndex μ j) = (centralWeight μ j : ℂ))
    (i : Fin r) : f ((a).symm (.inr i)) = (centralContentFactorWeight μ i : ℂ) :=
  (congrArg f (centralCut_zero_axis μ hμ i)).trans (hf (Fin.cast (centralContentValue_zero_card μ) i))

set_option maxHeartbeats 750000 in
/-- The factor types of the specified coarse lowest type, together with
the lowest-type property of its actual central factor. -/
structure CentralCutLowestProduct where
  exterior : CompactType Aₑ
  central : CompactType A₀
  product : IsRationalProductCompactType exterior central
    (corestrictCompactType (Φ).toBialgHom.toCoalgHom (Φ).injective (θ₀))
  exteriorOccurs : exterior.Occurs S.Y.coaction
  exteriorHighest : ∃ v, OriginalNativeMatrixHighestVector dₑ exterior.action
    (originalNativeCompactWeightCoordinates n (Z).lowestWeight ∘ (a).symm ∘ Sum.inl) v
  lowestCentral : (D₀).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) (Y)).coaction (zeroGradeCompactType d₀ h₀ central)
  highestCentral : (D₀).IsHighestWeight (zeroGradeCompactType d₀ h₀ central)
    (ω₀ (fun i ↦ (centralContentFactorWeight μ i : ℂ)))

local notation "L" => CentralCutLowestProduct μ hμ hc δa hX hδa hμa h23 S

set_option maxHeartbeats 750000 in
/-- The given lowest type determines actual factor types and a rational
product isomorphism on the original compact factors. -/
theorem centralCutLowestProduct_exists : Nonempty (L) := by
  let hAdapt := originalContentTransform_adapted n μ hμ centralContentValue
    centralContentValue_monotone centralContentValue_odd
  have hsep : ∀ i j, c ((a).symm (.inl i)) ≠ c ((a).symm (.inr j)) :=
    fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij)
  obtain ⟨τ, σ, hprod, F, hF, hco⟩ :=
    originalCompactType_product_decomposition (Φ) εₑ ε₀ hεₑ hε₀ (θ₀)
  obtain ⟨hτ, hσ⟩ := originalCompactType_product_factor_occurrences (Φ) εₑ ε₀ hεₑ hε₀
    (θ₀) τ σ hprod S.Y.coaction S.W.coaction (Z).inducing.coaction S.E S.E_bijective (Z).lowest.1
  obtain ⟨u, hu⟩ := originalAdaptedCartan_native_matrix_of_highest n μ hμ c hc hAdapt C
    (Z).lowestType (Z).lowestWeight (Z).lowest.2.1
  obtain ⟨v, hv⟩ := originalCompactProduct_first_highest c a (Φ)
    (zeroContentProductComplexHopfEquiv_matrix c) hsep (zeroContentProductAxes_nonzero_mono c)
    τ σ (θ₀) _ F hF hco u hu
  obtain ⟨w, hw⟩ := originalCompactProduct_spectator_highest c a (Φ)
    (zeroContentProductComplexHopfEquiv_matrix c) hsep (zeroContentProductAxes_zero_mono c)
    τ σ (θ₀) _ F hF hco u hu
  obtain ⟨hlow, hhighest⟩ := originalAdapted_zeroFactor_lowest_of_factors n μ hμ c hc hAdapt C
    S.Y.coaction S.W.coaction (Z).inducing S.E S.E_bijective (Z).lowestType (Z).lowestWeight (Z).lowest
    τ σ hτ hσ v w hv hw
  refine ⟨⟨τ, σ, hprod, hτ, ⟨v, hv⟩, ?_, ?_⟩⟩
  · exact lowest_type_on_zeroGradeObject d₀ h₀ S.W S.W_harishChandra (zeroGradeCompactType d₀ h₀ σ) hlow
  · have hrow : originalNativeCompactWeightCoordinates n (Z).lowestWeight ∘ (a).symm ∘ Sum.inr =
        fun i : Fin r ↦ (centralContentFactorWeight μ i : ℂ) :=
      funext (centralCut_restrict_weight μ hμ (originalNativeCompactWeightCoordinates n (Z).lowestWeight)
        (centralSelectedLevi_lowestWeight_coordinates n μ hμ hc X δa hX hδa hμa h23))
    exact Eq.mp (congrArg (fun w : Fin r → ℂ ↦
      (D₀).IsHighestWeight (zeroGradeCompactType d₀ h₀ σ) (ω₀ w)) hrow) hhighest

include hμ in
private theorem exteriorAxis_outside (i : Fin k) :
    ((a).symm (.inl i)).val < (positiveIndices μ).card ∨
      n - (negativeIndices μ).card ≤ ((a).symm (.inl i)).val := by
  by_contra! h
  let t := (a).symm (.inl i)
  let j : Fin (centralRank μ) := ⟨t.val - (positiveIndices μ).card, by
    have := exterior_counts_le μ
    unfold centralRank
    omega⟩
  have ht : t = centralIndex μ j := by
    apply Fin.ext
    change t.val = (positiveIndices μ).card + j.val
    dsimp [j]
    omega
  apply zeroContentProductAxes_nonzero c i
  change c t = 0
  rw [ht]
  exact centralContentValue_centralIndex μ hμ j

include hμ in
private theorem centralCut_shift_blocks
    (ν : Fin n → ℤ) (f g : Fin n → ℂ)
    (hext : ∀ i : Fin n, i.val < (positiveIndices μ).card ∨
      n - (negativeIndices μ).card ≤ i.val → ν i = μ i)
    (hcent : ∀ j : Fin (centralRank μ), f (centralIndex μ j) = (centralWeight μ j : ℂ))
    (hcoord : ∀ i, g i = f i + ((ν i : ℂ) - (μ i : ℂ))) :
    (∀ i : Fin k, g ((a).symm (.inl i)) = f ((a).symm (.inl i))) ∧
    (∀ i : Fin r, g ((a).symm (.inr i)) = (centralContentFactorWeight μ i : ℂ) +
      (ν ((a).symm (.inr i)) : ℂ) - (μ ((a).symm (.inr i)) : ℂ)) := by
  constructor
  · intro i
    rw [hcoord, hext _ (exteriorAxis_outside μ hμ i), sub_self, add_zero]
  · intro i
    rw [hcoord, centralCut_restrict_weight μ hμ f hcent i, add_sub_assoc]

private theorem centralCut_corestrict_property
    {R R' : Type} [CommRing R] [HopfAlgebra ℝ R] [CommRing R'] [HopfAlgebra ℝ R']
    (f : (ℂ ⊗[ℝ] R) →ₗc[ℂ] (ℂ ⊗[ℝ] R')) (hf : Function.Injective f)
    (τ : CompactType R) (prop : ∀ m : ℕ, RationalRepresentation R' (Fin m → ℂ) → Prop)
    (h : prop τ.dim (corestrictRationalComodule f τ.action)) :
    prop (corestrictCompactType f hf τ).dim (corestrictCompactType f hf τ).action := h

private theorem centralCut_zero_highest {t : ℕ} (d : Fin t → ℝ) (hd : d = 0)
    (τ : CompactType (compactSymplecticCoordinateAlgebra t)) (β : Fin t → ℂ)
    (hτ : (originalNativeCompactWeightData t).IsHighestWeight τ (originalNativeCompactWeight t β)) :
    let e := (zeroGradeCoordinateEquiv d hd).symm
    let σ := corestrictCompactType e.toBialgHom.toCoalgHom e.injective τ
    ∃ y, OriginalNativeMatrixHighestVector d σ.action β y := by
  intro e σ
  have h := zeroGradeCompact_native_of_highest d hd τ (originalNativeCompactWeight t β) hτ
  rw [originalNativeCompactWeight_coordinates] at h
  exact centralCut_corestrict_property (R := compactSymplecticCoordinateAlgebra t)
    (R' := compactLeviCoordinateAlgebra t d) e.toBialgHom.toCoalgHom e.injective τ
    (fun _ action ↦ ∃ y, OriginalNativeMatrixHighestVector d action β y) h

set_option maxHeartbeats 750000 in
private theorem centralCut_product_highest
    (δₑ : CompactType Aₑ) (τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (π : CompactType (Aₑ ⊗[ℝ] A₀))
    (hπ : IsRationalProductCompactType δₑ
      (corestrictCompactType (Ψ).symm.toBialgHom.toCoalgHom (Ψ).symm.injective τ) π)
    (ξ : (C).Weight) (α : Fin k → ℂ) (β : Fin r → ℂ)
    (hleft : ∀ i, originalNativeCompactWeightCoordinates n ξ ((a).symm (.inl i)) = α i)
    (hright : ∀ i, originalNativeCompactWeightCoordinates n ξ ((a).symm (.inr i)) = β i)
    (hδ : ∃ x, OriginalNativeMatrixHighestVector dₑ δₑ.action α x)
    (hτ : (D₀).IsHighestWeight τ (ω₀ β)) :
    (C).IsLeviHighestWeight (productLeviCompactType (Φ) π) ξ := by
  let τz := corestrictCompactType (Ψ).symm.toBialgHom.toCoalgHom (Ψ).symm.injective τ
  let hAdapt := originalContentTransform_adapted n μ hμ centralContentValue
    centralContentValue_monotone centralContentValue_odd
  exact centralCut_ordered_product_highest μ hμ c hc hAdapt C a (Φ)
    (zeroContentProductComplexHopfEquiv_matrix c)
    (zeroContentProductAxes_nonzero_mono c).monotone (zeroContentProductAxes_zero_mono c).monotone
    δₑ τz π hπ ξ α β hleft hright hδ (centralCut_zero_highest d₀ h₀ τ β hτ)

set_option maxHeartbeats 750000 in
private theorem centralCut_residual_by_scalar {R R' U : Type}
    [CommRing R] [HopfAlgebra ℝ R] [CommRing R'] [HopfAlgebra ℝ R']
    [AddCommGroup U] [Module ℂ U]
    (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] (ℂ ⊗[ℝ] R')) (d : RationalRepresentation R U)
    (H G : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (δ : CompactType R) (τ : CompactType R')
    (hs : G ≠ 0 → ∃ b : ℝ, b ≠ 0 ∧ H = (b : ℂ) • G)
    (hp : ∃ u : (corestrictCompactType e.toBialgHom.toCoalgHom e.injective δ).isotypic
      (corestrictRationalComodule («C» := ℂ ⊗[ℝ] R) («D» := ℂ ⊗[ℝ] R')
        e.toBialgHom.toCoalgHom d), 0 < (G u u).re)
    (hn : ∃ v : τ.isotypic (corestrictRationalComodule («C» := ℂ ⊗[ℝ] R) («D» := ℂ ⊗[ℝ] R')
      e.toBialgHom.toCoalgHom d),
      (G v v).re < 0) :
    ∃ u ∈ δ.isotypic d, ∃ v ∈ (corestrictCompactType e.symm.toBialgHom.toCoalgHom
      e.symm.injective τ).isotypic d, (H u u).re * (H v v).re < 0 := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hn
  have hG : G ≠ 0 := by
    intro hz
    simp only [hz, LinearMap.zero_apply, Complex.zero_re, lt_self_iff_false] at hu
  obtain ⟨b, hb, hscale⟩ := hs hG
  let τz := corestrictCompactType e.symm.toBialgHom.toCoalgHom e.symm.injective τ
  have hu₀ : u.val ∈ δ.isotypic d :=
    (compactType_isotypic_corestrict_eq e.toBialgHom.toCoalgHom e.injective δ d).le u.property
  have hv₀ : v.val ∈ τz.isotypic d := by
    have ht := compactType_isotypic_corestrict_eq e.symm.toBialgHom.toCoalgHom e.symm.injective τ
      (corestrictRationalComodule («C» := ℂ ⊗[ℝ] R) («D» := ℂ ⊗[ℝ] R') e.toBialgHom.toCoalgHom d)
    exact (congrArg τz.isotypic (corestrictRationalComodule_equiv_cancel e d)).le (ht.ge v.property)
  have hdiag (x : U) : (H x x).re = b * (G x x).re := by
    rw [hscale]
    change ((b : ℂ) * G x x).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact ⟨u.val, hu₀, v.val, hv₀, centralCut_opposite_scaled hb
    (hdiag u.val) (hdiag v.val) (mul_neg_of_pos_of_neg hu hv)⟩

set_option maxHeartbeats 750000 in
private theorem centralCut_residual_descend {R R' g h K : Type}
    [CommRing R] [HopfAlgebra ℝ R] [CommRing R'] [HopfAlgebra ℝ R']
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (P₁ : GKCoordinates (ℂ ⊗[ℝ] R) g) [P₁.Presentation] (P₂ : GKCoordinates (ℂ ⊗[ℝ] R') h) [P₂.Presentation]
    (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] (ℂ ⊗[ℝ] R')) (j : h ≃ₗ⁅ℂ⁆ g)
    (Γ₁ : PairConjugation P₁) (Γ₂ : PairConjugation P₂)
    (hi : ∀ z, j (P₂.inclusion z) = P₁.inclusion (coordinateTangentMap e.toBialgHom z))
    (ha : ∀ (p : (ℂ ⊗[ℝ] R') →ₐ[ℂ] ℂ) (z : h),
      j (atPoint p P₂.adjoint z) = atPoint (p.comp e.toBialgHom.toAlgHom) P₁.adjoint (j z))
    (hsep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] R'))
    (ε : K →* WithConv ((ℂ ⊗[ℝ] R) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun l ↦ (ε l).ofConv)
    (hfix : ∀ l, Γ₁.coordinate.point (ε l) = ε l)
    (hcont : ∀ x, Continuous fun l ↦ (ε l).ofConv x)
    (W : Representations.{0} P₁) (hW : W.IsIrreducible) (hHC : W.IsHarishChandra)
    (HW : W.InvariantHermitianForm Γ₁) (hHW : HW.toForm ≠ 0)
    (δ : CompactType R) (τ : CompactType R')
    (hdesc : ∀ G, HasDescendedForm P₁ P₂ e j Γ₁ Γ₂ hi ha hsep W G)
    (hres : pairResidualSigns P₂ Γ₂
      (pairCoordinateTransport P₁ P₂ e.toBialgHom j.toLieHom hi ha hsep W)
      (corestrictCompactType e.toBialgHom.toCoalgHom e.injective δ) τ) :
    ∃ u ∈ δ.isotypic W.coaction, ∃ v ∈ (corestrictCompactType
      e.symm.toBialgHom.toCoalgHom e.symm.injective τ).isotypic W.coaction,
      (HW.toForm u u).re * (HW.toForm v v).re < 0 := by
  obtain ⟨G, _, hp, hn⟩ := hres
  rw [pairCoordinateTransport_coaction] at hp hn
  refine centralCut_residual_by_scalar (R := R) (R' := R') (U := W.V) e W.coaction
    HW.toForm G.toForm δ τ ?_ hp hn
  intro hG
  obtain ⟨G₁, hG₁⟩ := hdesc G
  obtain ⟨b, hb, heq⟩ := Representations.InvariantHermitianForm.pair_exists_nonzero_real_scalar
    ε hε hfix G₁ HW hcont hW (W.admissible hHC) (fun hz ↦ hG (hG₁.symm.trans hz)) hHW
  exact ⟨b, hb, heq.trans (congrArg (fun J ↦ (b : ℂ) • J) hG₁)⟩

set_option maxHeartbeats 750000 in
private theorem centralCut_residual_signs {t : ℕ} (d : Fin t → ℝ) (hd : d = 0)
    (W : Representations.{0} (originalGradedLeviPair t d))
    (hW : W.IsIrreducible) (hHC : W.IsHarishChandra)
    (HW : W.InvariantHermitianForm (originalGradedLeviPairConjugation t d))
    (hHW : HW.toForm ≠ 0) (δ : CompactType (compactLeviCoordinateAlgebra t d))
    (τ : CompactType (compactSymplecticCoordinateAlgebra t))
    (hres : MovingSignResidualSigns (zeroGradeModule d hd W) (zeroGradeCompactType d hd δ) τ) :
    ∃ u ∈ δ.isotypic W.coaction, ∃ v ∈ (corestrictCompactType
      (zeroGradeCoordinateEquiv d hd).symm.toBialgHom.toCoalgHom
      (zeroGradeCoordinateEquiv d hd).symm.injective τ).isotypic W.coaction,
      (HW.toForm u u).re * (HW.toForm v v).re < 0 :=
  centralCut_residual_descend (R := compactLeviCoordinateAlgebra t d)
    (R' := compactSymplecticCoordinateAlgebra t)
    (originalGradedLeviPair t d) (originalSymplecticCartanPair t).pairCoordinates
    (zeroGradeCoordinateEquiv d hd) (zeroGradeLieEquiv d hd)
    (originalGradedLeviPairConjugation t d) (originalSymplecticPairConjugation t)
    (zeroGradePair_inclusion d hd) (zeroGradePair_adjoint d hd)
    (compactCoordinateAlgebraicPointsSeparate t)
    (compactLeviRealPointHom t d) (compactLeviRealPointHom_separating t d)
    (compactLeviRealPointHom_fixed t d) (continuous_compactLeviRealPointHom_evaluation t d)
    W hW hHC HW hHW δ τ (exists_zeroGradeModule_form_inverse t d hd W) hres

private theorem centralCut_real_product {x y z : ℂ} (h : z = x * y) (hi : x.im = 0) :
    z.re = x.re * y.re := by
  rw [h, Complex.mul_re, hi, zero_mul, sub_zero]

set_option maxHeartbeats 750000 in
/-- The same nonisotropic exterior vector transfers the two signs to
the prescribed lowest and detecting types of the Levi. -/
private theorem centralCut_tensor_signs {R R₁ R₂ g g₁ g₂ K₁ K₂ : Type}
    [CommRing R] [HopfAlgebra ℝ R]
    [CommRing R₁] [HopfAlgebra ℝ R₁] [CommRing R₂] [HopfAlgebra ℝ R₂]
    [LieRing g] [LieAlgebra ℂ g] [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
    [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁] [T2Space K₁]
    [CompactSpace K₁] [MeasurableSpace K₁] [BorelSpace K₁] [Group K₂]
    {P' : GKCoordinates (ℂ ⊗[ℝ] R) g} [P'.Presentation]
    {P₁ : GKCoordinates (ℂ ⊗[ℝ] R₁) g₁} [P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] R₂) g₂} [P₂.Presentation]
    {γ : PairConjugation P'} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
    {j : g₁ × g₂ →ₗ⁅ℂ⁆ g} {M : Representations.{0} P'}
    (e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] (ℂ ⊗[ℝ] (R₁ ⊗[ℝ] R₂)))
    (F : HermitianLeviTensorFactors P' P₁ P₂ γ γ₁ γ₂ e.toBialgHom.toCoalgHom j M)
    (ε₁ : K₁ →* WithConv ((ℂ ⊗[ℝ] R₁) →ₐ[ℂ] ℂ))
    (ε₂ : K₂ →* WithConv ((ℂ ⊗[ℝ] R₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun l ↦ (ε₁ l).ofConv)
    (hε₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (hfix : ∀ l, γ₁.coordinate.point (ε₁ l) = ε₁ l)
    (hcont : ∀ z, Continuous fun l ↦ (ε₁ l).ofConv z)
    (δ : CompactType R₁) (σ τ : CompactType R₂) (hδ : δ.Occurs F.Y.coaction)
    (θ : LeviCompactType (ℂ ⊗[ℝ] R)) (π : CompactType (R₁ ⊗[ℝ] R₂))
    (hθ : IsRationalProductCompactType δ σ
      (corestrictCompactType e.toBialgHom.toCoalgHom e.injective
        (⟨θ.dim, θ.action, θ.simple⟩ : CompactType R)))
    (hπ : IsRationalProductCompactType δ τ π)
    (hs : ∃ u ∈ σ.isotypic F.W.coaction, ∃ v ∈ τ.isotypic F.W.coaction,
      (F.HW.toForm u u).re * (F.HW.toForm v v).re < 0) :
    (productLeviCompactType e π).Occurs M.coaction ∧
      ∃ u : θ.isotypic M.coaction, ∃ v : (productLeviCompactType e π).isotypic M.coaction,
        (F.b.toForm u u).re * (F.b.toForm v v).re < 0 := by
  obtain ⟨u, hu, v, hv, hop⟩ := hs
  obtain ⟨w, hw, hw₀⟩ := Representations.InvariantHermitianForm.pair_occurring_type_has_nonisotropic_vector
    ε₁ hε₁ hfix F.HY hcont F.Y_irreducible F.HY_ne_zero δ hδ
  have him : (F.HY.toForm w w).im = 0 := Complex.conj_eq_iff_im.mp (F.HY.hermitian.eq w w)
  have hre : (F.HY.toForm w w).re ≠ 0 := fun h ↦ hw₀ (Complex.ext h him)
  let dz := corestrictRationalComodule («C» := ℂ ⊗[ℝ] R) («D» := ℂ ⊗[ℝ] (R₁ ⊗[ℝ] R₂))
    e.toBialgHom.toCoalgHom M.coaction
  letI := productRationalTensor F.Y.coaction F.W.coaction
  letI := dz
  have hmem (σ' : CompactType R₂) (π' : CompactType (R₁ ⊗[ℝ] R₂))
      (hπ' : IsRationalProductCompactType δ σ' π')
      (x : F.W.V) (hx : x ∈ σ'.isotypic F.W.coaction) :
      F.E (w ⊗ₜ[ℂ] x) ∈ π'.isotypic dz := by
    obtain ⟨f, hf⟩ := hπ'
    have ht := tmul_mem_rational_isotypic_product ε₁ ε₂ hε₁ hε₂ δ σ' π' f hf
      F.Y.coaction F.W.coaction hw hx
    exact rationalCompactType_isotypic_map_le (productRationalTensor F.Y.coaction F.W.coaction)
      dz F.E π' ⟨w ⊗ₜ[ℂ] x, ht, rfl⟩
  let θc : CompactType R := ⟨θ.dim, θ.action, θ.simple⟩
  have hU : F.E (w ⊗ₜ[ℂ] u) ∈ θ.isotypic M.coaction :=
    (compactType_isotypic_corestrict_eq e.toBialgHom.toCoalgHom e.injective θc M.coaction).le
      (hmem σ _ hθ u hu)
  have hV : F.E (w ⊗ₜ[ℂ] v) ∈ (productLeviCompactType e π).isotypic M.coaction :=
    (productLeviCompactType_isotypic e π M).ge (hmem τ π hπ v hv)
  have hsign := centralCut_opposite_scaled hre
    (centralCut_real_product (F.E_form w w u u) him)
    (centralCut_real_product (F.E_form w w v v) him) hop
  have hvne : F.E (w ⊗ₜ[ℂ] v) ≠ 0 := by
    intro hz
    apply ne_of_lt hsign
    rw [hz, map_zero, Complex.zero_re, mul_zero]
  exact ⟨leviType_occurs_of_mem_isotypic (productLeviCompactType e π) M.coaction hV hvne,
    ⟨_, hU⟩, ⟨_, hV⟩, hsign⟩

set_option maxHeartbeats 1200000 in
/-- Transfer the two residual signs through the original coarse
tensor isomorphism. The detecting weight is expressed on the original
central axes, so this applies after either orientation has been transported. -/
theorem moving_sign_first_level_of_actual_central_factor
    (L₀ : L) (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (m + 1)) X) (hH : H.Nondegenerate)
    {η τ₀ : Fin (centralRank μ) → ℤ} (hA : SignAmbientOccurrence μ η τ₀)
    (τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hτ : (D₀).IsHighestWeight τ (ω₀ (fun i ↦ (centralContentFactorWeight μ i : ℂ) +
      (Classical.choose hA ((a).symm (.inr i)) : ℂ) - (μ ((a).symm (.inr i)) : ℂ))))
    (hres : MovingSignResidualSigns (Y).obj (zeroGradeCompactType d₀ h₀ L₀.central) τ) :
    SignAmbientTypeOccurs X μ hA ∧ IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (m + 1)) D X) := by
  let ν := Classical.choose hA
  let Δ := Sub.sub (α := (C).Weight) (ω (fun i ↦ (ν i : ℂ))) (I).weight
  let ξ : (C).Weight := (Z).lowestWeight + Δ
  let τz := corestrictCompactType (Ψ).symm.toBialgHom.toCoalgHom (Ψ).symm.injective τ
  have hblocks := centralCut_shift_blocks μ hμ ν
    (originalNativeCompactWeightCoordinates n (Z).lowestWeight)
    (originalNativeCompactWeightCoordinates n ξ) (Classical.choose_spec hA).2.1
    (centralSelectedLevi_lowestWeight_coordinates n μ hμ hc X δa hX hδa hμa h23)
    (centralCut_shift_coordinates (W := (C).Weight) (originalNativeCompactWeightCoordinates n)
      (Z).lowestWeight (ω (fun i ↦ (ν i : ℂ))) (I).weight
      (originalNativeCompactWeight_coordinates n (fun i ↦ (ν i : ℂ)))
      (originalNativeCompactWeight_coordinates n (fun i ↦ (μ i : ℂ))))
  obtain ⟨π, hπ⟩ := exists_rationalProductCompactType εₑ ε₀ hεₑ hε₀ L₀.exterior τz
  let T := productLeviCompactType (Φ) π
  have hh := centralCut_product_highest μ hμ hc L₀.exterior τ π hπ ξ
    (originalNativeCompactWeightCoordinates n (Z).lowestWeight ∘ (a).symm ∘ Sum.inl)
    (fun i ↦ (centralContentFactorWeight μ i : ℂ) +
      (ν ((a).symm (.inr i)) : ℂ) - (μ ((a).symm (.inr i)) : ℂ))
    hblocks.1 hblocks.2 L₀.exteriorHighest hτ
  have hs := centralCut_residual_signs d₀ h₀ S.W S.W_irreducible
    S.W_harishChandra S.HW S.HW_ne_zero L₀.central τ hres
  obtain ⟨hocc, u, v, hsign⟩ := centralCut_tensor_signs (R := compactLeviCoordinateAlgebra n c)
    (R₁ := Aₑ) (R₂ := A₀) (Φ) S εₑ ε₀ hεₑ hε₀ (compactLeviRealPointHom_fixed k dₑ)
    (continuous_compactLeviRealPointHom_evaluation k dₑ) L₀.exterior L₀.central τz
    L₀.exteriorOccurs (Z).lowestType π L₀.product hπ hs
  exact moving_sign_ambient_detection_of_selected_signs I h23 μ rfl hA H hH S.b S.b_nondegenerate
    T hocc hh u v hsign

/-- In the moving-sign case the oriented lowest row has strictly more
positive than negative entries and hence differs from its dual. -/
theorem sign_normal_weight_ne_dual {t s j b : ℕ} (hj : 0 < j) (hlen : 2 * s + j + b = t)
    (η : Fin t → ℤ)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    η ≠ dualWeight η := by
  let i : Fin t := ⟨s, by omega⟩
  have hi : i.val < s + j := by dsimp [i]; omega
  have hr : i.rev.val < s + j + b := by
    simp only [Fin.val_rev, i]
    omega
  have hval : η i = 1 := by rw [hform, if_pos hi]
  have hpos : 0 ≤ η i.rev := by
    rw [hform i.rev]
    by_cases hlt : i.rev.val < s + j
    · rw [if_pos hlt]
      exact zero_le_one
    · simp only [if_neg hlt, if_pos hr, le_refl]
  intro h
  have he := congrFun h i
  change η i = -η i.rev at he
  omega

include hμ in
/-- The detecting row recovered from the ambient weight in the direct
orientation is exactly the prescribed central detecting weight. -/
theorem signAmbientOccurrence_direct_central_row {s j b : ℕ} (hj : 0 < j)
    (hlen : 2 * s + j + b = r)
    (hform : ∀ i, centralContentFactorWeight μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (hA : SignAmbientOccurrence μ (centralWeight μ) (signDetectingWeight s j b)) :
    (fun i : Fin r ↦ (centralContentFactorWeight μ i : ℂ) +
      (Classical.choose hA ((a).symm (.inr i)) : ℂ) - (μ ((a).symm (.inr i)) : ℂ)) =
      fun i : Fin r ↦ (signDetectingWeight s j b i : ℂ) := by
  have hlen' := hlen.trans (centralContentValue_zero_card μ)
  have hform' (j₀ : Fin (centralRank μ)) : centralWeight μ j₀ =
      if j₀.val < s + j then 1 else if j₀.val < s + j + b then 0 else -1 := by
    simpa [centralContentFactorWeight, Function.comp_apply] using
      hform (Fin.cast (centralContentValue_zero_card μ).symm j₀)
  have hne := sign_normal_weight_ne_dual hj hlen' (centralWeight μ) hform'
  obtain ⟨_, _, hd | hr, _⟩ := Classical.choose_spec hA
  · funext i
    let j₀ := Fin.cast (centralContentValue_zero_card μ) i
    have haxis : (a).symm (.inr i) = centralIndex μ j₀ := centralCut_zero_axis μ hμ i
    rw [haxis]
    have h := hd.2 j₀
    change centralWeight μ j₀ + (Classical.choose hA (centralIndex μ j₀) - μ (centralIndex μ j₀)) =
      signDetectingWeight s j b j₀ at h
    have h' := congrArg (fun x : ℤ ↦ (x : ℂ)) h
    simpa [centralContentFactorWeight, Function.comp_apply, add_sub_assoc, signDetectingWeight, j₀] using h'
  · exact (hne hr.1).elim

include hμ in
/-- For the dual orientation the compact factor of the ambient detecting
type has the dual of the detecting weight in the oriented central pair. -/
theorem signAmbientOccurrence_reflected_central_row {s j b : ℕ} (hj : 0 < j)
    (hlen : 2 * s + j + b = r)
    (hform : ∀ i, dualWeight (centralContentFactorWeight μ) i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (hA : SignAmbientOccurrence μ (dualWeight (centralWeight μ)) (signDetectingWeight s j b)) :
    (fun i : Fin r ↦ (centralContentFactorWeight μ i : ℂ) +
      (Classical.choose hA ((a).symm (.inr i)) : ℂ) - (μ ((a).symm (.inr i)) : ℂ)) =
      fun i : Fin r ↦ (dualWeight (signDetectingWeight s j b) i : ℂ) := by
  let e := (centralContentValue_zero_card μ)
  have hlen' : 2 * s + j + b = centralRank μ := hlen.trans e
  have hrev (i : Fin r) : (Fin.cast e i).rev = Fin.cast e i.rev := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_cast]
    omega
  have hform' (i : Fin (centralRank μ)) : dualWeight (centralWeight μ) i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
    let i₀ := Fin.cast e.symm i
    have hi : Fin.cast e i₀ = i := by simp [i₀]
    rw [← hi]
    change -centralWeight μ (Fin.cast e i₀).rev = _
    rw [hrev]
    simpa only [dualWeight, centralContentFactorWeight, Function.comp_apply, Fin.val_cast] using hform i₀
  have hne : dualWeight (centralWeight μ) ≠ centralWeight μ := by
    have h := sign_normal_weight_ne_dual hj hlen' (dualWeight (centralWeight μ)) hform'
    have hh : dualWeight (dualWeight (centralWeight μ)) = centralWeight μ := by
      funext i
      simp [dualWeight]
    rwa [hh] at h
  obtain ⟨_, _, hd | hr, _⟩ := Classical.choose_spec hA
  · exact (hne hd.1).elim
  · funext i
    let i₀ := Fin.cast e i
    have haxis : (a).symm (.inr i) = centralIndex μ i₀ := centralCut_zero_axis μ hμ i
    rw [haxis]
    have h := hr.2 i₀.rev
    simp only [dualWeight, Fin.rev_rev] at h
    have h' : centralWeight μ i₀ + Classical.choose hA (centralIndex μ i₀) - μ (centralIndex μ i₀) =
        -signDetectingWeight s j b i₀.rev := by
      rw [← h, neg_sub, sub_neg_eq_add, add_sub_assoc]
      exact add_comm _ _
    have hh := congrArg (fun x : ℤ ↦ (x : ℂ)) h'
    simpa [dualWeight, centralContentFactorWeight, Function.comp_apply, signDetectingWeight, i₀, hrev] using hh

end ClassicalFPP.SectionFour

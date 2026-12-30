import ClassicalFPP.SectionFourProductFirstHighest
import ClassicalFPP.SectionFourGradedProductHighest
import ClassicalFPP.SectionFourProductTypeOccurrence
import ClassicalFPP.SectionFourContentLeviProductModule
import ClassicalFPP.CanonicalProductPairTensor
import ClassicalFPP.SectionFourCompactLeviRealPoints

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option maxErrors 1
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open Langlands.RealCoveringGroups LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem coordinateEquivalence_inverse_coaction
    {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    (P : GKCoordinates A g) [P.Presentation] (Q : GKCoordinates B h) [Q.Presentation] (hB : AlgebraicPointsSeparate B)
    (a : A ≃ₐc[ℂ] B) (j : h ≃ₗ⁅ℂ⁆ g)
    (hi : ∀ D, j (Q.inclusion D) = P.inclusion (coordinateTangentMap a.toBialgHom D))
    (ha : ∀ (k : B →ₐ[ℂ] ℂ) (x : h),
      j (atPoint k Q.adjoint x) = atPoint (k.comp a.toAlgEquiv.toAlgHom) P.adjoint (j x))
    (Y : Representations.{0} Q) :
    corestrictRationalComodule a.toBialgHom.toCoalgHom
      (((pairCoordinateEquivalenceOfIso P Q hB a j hi ha).inverse.obj Y).coaction) = Y.coaction :=
  by
    dsimp only [pairCoordinateEquivalenceOfIso,pairCoordinateTransportEquivalence,
      pairCoordinateTransportFunctor]
    rw [pairCoordinateTransport_coaction]
    exact corestrictRationalComodule_equiv_cancel a.symm Y.coaction

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

section EqualGradings

variable {m : ℕ} {d d' : Fin m → ℝ} (he : d = d')

def regradeCompactType (τ : CompactType (compactLeviCoordinateAlgebra m d')) :
    CompactType (compactLeviCoordinateAlgebra m d) := he.symm ▸ τ

def regradeCompactAction {U : Type} [AddCommGroup U] [Module ℂ U]
    (u : RationalRepresentation (compactLeviCoordinateAlgebra m d') U) :
    RationalRepresentation (compactLeviCoordinateAlgebra m d) U := he.symm ▸ u

theorem regradeCompactType_occurs {U : Type} [AddCommGroup U] [Module ℂ U]
    (τ : CompactType (compactLeviCoordinateAlgebra m d'))
    (u : RationalRepresentation (compactLeviCoordinateAlgebra m d') U) :
    (regradeCompactType he τ).Occurs (regradeCompactAction he u) ↔ τ.Occurs u := by
  subst d'
  rfl

theorem regradeCompactAction_cancel {U : Type} [AddCommGroup U] [Module ℂ U]
    (u : RationalRepresentation (compactLeviCoordinateAlgebra m d') U) :
    regradeCompactAction he.symm (regradeCompactAction he u) = u := by
  subst d'
  rfl

theorem regradeCompactType_highest (τ : CompactType (compactLeviCoordinateAlgebra m d')) (ξ : Fin m → ℂ) :
    (∃ v, OriginalNativeMatrixHighestVector d (regradeCompactType he τ).action ξ v) ↔
      ∃ v, OriginalNativeMatrixHighestVector d' τ.action ξ v := by
  subst d'
  rfl

end EqualGradings

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The compact comparison of the transported tensor with its two
factor actions uses the actual defining-block coordinate equivalence. -/
theorem originalGradedLeviProduct_inverse_compactTensor {n p q : ℕ}
    (d : Fin n → ℝ) (a : Fin n ≃ Fin p ⊕ Fin q)
    (hsep : ∀ (i : Fin p) (j : Fin q), d (a.symm (.inl i)) ≠ d (a.symm (.inr j)))
    (habs : ∀ (i : Fin p) (j : Fin q), |d (a.symm (.inl i))| ≠ |d (a.symm (.inr j))|)
    (c₁ : Fin p → ℝ) (c₂ : Fin q → ℝ)
    (h₁ : d ∘ a.symm ∘ Sum.inl = c₁) (h₂ : d ∘ a.symm ∘ Sum.inr = c₂)
    (M : Representations.{0} (originalGradedLeviPair p c₁)) (N : Representations.{0} (originalGradedLeviPair q c₂))
    (h : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p c₁ ⊗[ℝ]
      compactLeviCoordinateAlgebra q c₂))) :
    let T := (originalGradedLeviProductAdmissibleEquivalenceOn d a hsep habs c₁ c₂ h₁ h₂).val
    let W := T.inverse.obj (productPairTensor (originalGradedLeviPair p c₁) (originalGradedLeviPair q c₂) h M N)
    let φ := compactLeviProductComplexHopfEquiv d a hsep
    letI := productRationalTensor (regradeCompactAction h₁ M.coaction) (regradeCompactAction h₂ N.coaction)
    letI := corestrictRationalComodule
      (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d)
      (D := ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (d ∘ a.symm ∘ Sum.inl) ⊗[ℝ]
        compactLeviCoordinateAlgebra q (d ∘ a.symm ∘ Sum.inr)))
      φ.toBialgHom.toCoalgHom W.coaction
    ∃ E : Hom ℂ (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (d ∘ a.symm ∘ Sum.inl) ⊗[ℝ]
        compactLeviCoordinateAlgebra q (d ∘ a.symm ∘ Sum.inr))) (M.V ⊗[ℂ] N.V) W.V, Function.Bijective E := by
  subst c₁
  subst c₂
  intro T W φ
  letI : TauCeti.Comodule ℂ
      (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (d ∘ a.symm ∘ Sum.inl) ⊗[ℝ]
        compactLeviCoordinateAlgebra q (d ∘ a.symm ∘ Sum.inr))) (M.V ⊗[ℂ] N.V) :=
    productRationalTensor M.coaction N.coaction
  letI : TauCeti.Comodule ℂ
      (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (d ∘ a.symm ∘ Sum.inl) ⊗[ℝ]
        compactLeviCoordinateAlgebra q (d ∘ a.symm ∘ Sum.inr))) W.V :=
    corestrictRationalComodule
      (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d)
      (D := ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (d ∘ a.symm ∘ Sum.inl) ⊗[ℝ]
        compactLeviCoordinateAlgebra q (d ∘ a.symm ∘ Sum.inr)))
      φ.toBialgHom.toCoalgHom W.coaction
  have hW := coordinateEquivalence_inverse_coaction
    (originalGradedLeviPair n d)
    (productPairCoordinates
      (originalGradedLeviPair p (d ∘ a.symm ∘ Sum.inl))
      (originalGradedLeviPair q (d ∘ a.symm ∘ Sum.inr))) h φ
    (contentLeviProductLieEquiv d a habs)
    (fun D ↦ originalGradedLevi_product_inclusion d a hsep D)
    (fun k x ↦ originalGradedLevi_product_adjoint_atPoint d a hsep (WithConv.toConv k) x)
    (productPairTensor
      (originalGradedLeviPair p (d ∘ a.symm ∘ Sum.inl))
      (originalGradedLeviPair q (d ∘ a.symm ∘ Sum.inr)) h M N)
  have ht := productPairTensor_coaction (originalGradedLeviPair p (d ∘ a.symm ∘ Sum.inl))
    (originalGradedLeviPair q (d ∘ a.symm ∘ Sum.inr)) h M N
  refine ⟨{ toLinearMap := LinearMap.id, map_coact := ?_ }, ?_⟩
  · simpa only [TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp] using
      (congrArg (fun coaction : TauCeti.Comodule ℂ
        (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (d ∘ a.symm ∘ Sum.inl) ⊗[ℝ]
          compactLeviCoordinateAlgebra q (d ∘ a.symm ∘ Sum.inr))) W.V ↦ coaction.coact)
        (hW.trans ht)).symm
  · exact Function.bijective_id

variable {n p q : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (d : Fin n → ℝ) (hd : d ≠ 0)
  (hadapt : ∀ β : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos β →
      0 ≤ (β.1 (originalNativeFullCartanParameter n d)).re)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalAdaptedGradingParabolic n μ hμ d hd hadapt))
  (a : Fin n ≃ Fin p ⊕ Fin q)
  (hl : StrictMono (fun i : Fin p ↦ a.symm (.inl i)))
  (hr : StrictMono (fun j : Fin q ↦ a.symm (.inr j)))
  (hsep : ∀ (i : Fin p) (j : Fin q), d (a.symm (.inl i)) ≠ d (a.symm (.inr j)))

local notation "d₁" => d ∘ a.symm ∘ Sum.inl
local notation "d₂" => d ∘ a.symm ∘ Sum.inr
local notation "A₀" => compactLeviCoordinateAlgebra n d
local notation "A₁" => compactLeviCoordinateAlgebra p d₁
local notation "A₂" => compactLeviCoordinateAlgebra q d₂
local notation "B" => ℂ ⊗[ℝ] A₀
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "φ" => compactLeviProductComplexHopfEquiv d a hsep
local notation "hφ" => compactLeviProductComplexHopfEquiv_matrix d a hsep
local notation "ε₁" => compactLeviRealPointHom p d₁
local notation "ε₂" => compactLeviRealPointHom q d₂
local notation "hε₁" => compactLeviRealPointHom_separating p d₁
local notation "hε₂" => compactLeviRealPointHom_separating q d₂

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (u : RationalRepresentation (compactLeviCoordinateAlgebra p (d ∘ a.symm ∘ Sum.inl)) U)
  (v : RationalRepresentation (compactLeviCoordinateAlgebra q (d ∘ a.symm ∘ Sum.inr)) V)
  (w : RationalRepresentation (compactLeviCoordinateAlgebra n d) W)
  (E : letI := productRationalTensor u v
    letI := corestrictRationalComodule
      (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d)
      (D := (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (d ∘ a.symm ∘ Sum.inl) ⊗[ℝ]
        compactLeviCoordinateAlgebra q (d ∘ a.symm ∘ Sum.inr))))
      (compactLeviProductComplexHopfEquiv d a hsep).toBialgHom.toCoalgHom w
    Hom ℂ (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (d ∘ a.symm ∘ Sum.inl) ⊗[ℝ]
        compactLeviCoordinateAlgebra q (d ∘ a.symm ∘ Sum.inr))) (U ⊗[ℂ] V) W)
  (hE : Function.Bijective E)

include hl hr hE in
/-- An occurring original highest weight restricts to actual occurring
highest weights on each of two ordered, disjoint-grade factors. -/
theorem originalAdapted_orderedLeviType_factors
    (θ : LeviCompactType B) (ξ : C.Weight) (ho : θ.Occurs w) (hh : C.IsLeviHighestWeight θ ξ) :
    ∃ (τ : CompactType A₁) (σ : CompactType A₂), τ.Occurs u ∧ σ.Occurs v ∧
      (∃ x, OriginalNativeMatrixHighestVector d₁ τ.action
        (originalNativeCompactWeightCoordinates n ξ ∘ a.symm ∘ Sum.inl) x) ∧
      ∃ y, OriginalNativeMatrixHighestVector d₂ σ.action
        (originalNativeCompactWeightCoordinates n ξ ∘ a.symm ∘ Sum.inr) y := by
  let θ₀ : CompactType A₀ := ⟨θ.dim, θ.action, θ.simple⟩
  have hdecomposition := originalCompactType_product_decomposition (φ) ε₁ ε₂ hε₁ hε₂ θ₀
  obtain ⟨τ, σ, hprod, F, hF, hco⟩ := hdecomposition
  have hoccurrences := originalCompactType_product_factor_occurrences (φ) ε₁ ε₂ hε₁ hε₂
    θ₀ τ σ hprod u v w E hE ho
  obtain ⟨hτ, hσ⟩ := hoccurrences
  have hhighest := originalAdaptedCartan_native_matrix_of_highest n μ hμ d hd hadapt C θ ξ hh
  obtain ⟨x, hx⟩ := hhighest
  exact ⟨τ, σ, hτ, hσ,
    originalCompactProduct_first_highest d a (φ) hφ hsep hl τ σ θ₀ _ F hF hco x hx,
    originalCompactProduct_spectator_highest d a (φ) hφ hsep hr τ σ θ₀ _ F hF hco x hx⟩

include hl hr hE in
/-- The two occurring highest weights join to an occurring compact
highest weight on the original Levi. -/
theorem originalAdapted_orderedLeviType_join
    (τ : CompactType A₁) (σ : CompactType A₂) (hτ : τ.Occurs u) (hσ : σ.Occurs v)
    (ξ : C.Weight) (x : Fin τ.dim → ℂ) (y : Fin σ.dim → ℂ)
    (hx : OriginalNativeMatrixHighestVector d₁ τ.action
      (originalNativeCompactWeightCoordinates n ξ ∘ a.symm ∘ Sum.inl) x)
    (hy : OriginalNativeMatrixHighestVector d₂ σ.action
      (originalNativeCompactWeightCoordinates n ξ ∘ a.symm ∘ Sum.inr) y) :
    ∃ θ : LeviCompactType B, θ.Occurs w ∧ C.IsLeviHighestWeight θ ξ := by
  obtain ⟨θ₀, ho, F, hF, hco⟩ := originalCompactType_product_occurrence (φ) ε₁ ε₂ hε₁ hε₂
    u v w E hE τ σ hτ hσ
  let θ : LeviCompactType B := ⟨θ₀.dim, θ₀.action, θ₀.simple⟩
  refine ⟨θ, ho, ?_⟩
  apply originalAdaptedCartan_product_highest n μ hμ d hd hadapt C (p := p) (q := 0) (r := q)
    a (φ).symm.toBialgHom ?_ ?_ hr.monotone ?_ ?_ τ σ θ ξ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
    x y ?_ hy F hF.1 hco
  · intro i j hij
    change a.symm (.inl i) ≤ a.symm (.inl j)
    exact hl.monotone hij
  · intro i
    exact Fin.elim0 i
  · intro Y
    exact originalCompactProductLeftCoordinate_nativeTangent n d a (φ) hφ Y
  · intro Y
    exact originalCompactProductRightCoordinate_nativeTangent n d a (φ) hφ Y
  · refine ⟨hx.1, hx.2.1, ?_⟩
    intro Y htop _
    exact hx.2.2 Y (fun i j hij ↦ htop i j hij)

end ClassicalFPP.SectionFour

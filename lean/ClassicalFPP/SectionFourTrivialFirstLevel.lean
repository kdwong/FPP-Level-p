import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourTrivialActualProductTransfer
import ClassicalFPP.SectionFourTrivialOriginalCompactReferenceForms
import ClassicalFPP.SectionFourReductiveProductWitness
import ClassicalFPP.SectionFourLemma47Formalization
import ClassicalFPP.RealPointHermitianAlgebraic

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n p r m : ℕ}

local notation "rank" => r + 1
local notation "C" => compactSymplecticCoordinateAlgebra rank
local notation "P" => originalSymplecticCartanPair rank
local notation "K" => WithConv (C →ₐ[ℝ] ℝ)
local notation "κ" => complexPointHom C
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "τweight" τ => originalNativeCompactWeight rank (fun i ↦ (τ i : ℂ))
local notation "SympConj" => originalSymplecticPairConjugation rank

/-- The detecting compact type and the restored ambient strip, with opposite
signs for the prescribed residual quotient at the original parameter. -/
abbrev PrescribedTrivialLineSignConclusion (δ : CompactType C)
    (Q : Ray → Representations (P).pairCoordinates) (η : Fin rank → ℤ)
    (μ : Fin n → ℤ) (m p : ℕ) (hlen : (positiveIndices μ).card - p + rank ≤ n) : Prop :=
  ∃ (γ : CompactType C) (τ : Fin rank → ℤ) (ν : Fin n → ℤ)
    (B₀ : (Q zeroRay).InvariantHermitianForm SympConj),
    B₀.toForm.Nondegenerate ∧
    (originalNativeCompactWeightData rank).IsHighestWeight γ (τweight τ) ∧
    γ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare rank)) ∧
    τ 0 ≤ (m + 1 : ℕ) + 1 ∧ IsHorizontalTwoStrip η τ ∧ IsHorizontalTwoStrip μ ν ∧
    (∀ i : Fin rank, ν ⟨(positiveIndices μ).card - p + i.val, by
      have := i.isLt; omega⟩ - μ ⟨(positiveIndices μ).card - p + i.val, by
      have := i.isLt; omega⟩ = τ i - η i) ∧
    (∀ i, i.val < (positiveIndices μ).card - p ∨ (positiveIndices μ).card - p + rank ≤ i.val →
      ν i = μ i) ∧
    ∃ u : δ.isotypic (Q zeroRay).coaction, ∃ v : γ.isotypic (Q zeroRay).coaction,
      0 < (B₀.toForm u u).re ∧ (B₀.toForm v v).re < 0

section AmbientTransfer

variable {B A₂ g₂ K₂ : Type} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂] [Group K₂]
    {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂}
    {q₀ : ProperThetaStableParabolic (originalSymplecticCartanPair (n + 1)) B}
    {C₀ : BottomLayerCartan (originalNativeCompactWeightData (n + 1)) q₀}
    {X : HC.{0} (splitSymplecticPresentation (n + 1)).pair}

/-- The residual conclusion of Proposition 4.10 implies first-level
indefiniteness through the specified Levi product and the bottom-layer
comparison. The weight comparison concerns the restored row and the
tensor product with the fixed spectator type. -/
theorem proposition410_trivialLine_first_level
    (I₀ : ABPTV.BottomLayerInput C₀ X)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (F : (I₀.selectedLevi h23).LeviForm) (hF : F.toForm.Nondegenerate)
    (μ : Fin (n + 1) → ℤ)
    (hμ : I₀.weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (δ : CompactType C) (η : Fin rank → ℤ)
    (hlen : (positiveIndices μ).card - p + rank ≤ n + 1)
    (Q : Ray → Representations (P).pairCoordinates)
    (hQ : (Q zeroRay).IsIrreducible) (hfin : HasFiniteMultiplicities (Q zeroRay).coaction)
    (hδ : δ.Occurs (Q zeroRay).coaction)
    (W : Representations P₂) (hW : W.IsIrreducible)
    (L : SectionThree.LeviProductPresentation (q₀.leviPairConjugation C₀.realAdjoint)
      SympConj γ₂ (I₀.selectedLevi h23).inducing (Q zeroRay) W)
    (ε₂ : K₂ →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₂ : SeparatingPointFamily fun k ↦ (ε₂ k).ofConv)
    (hr₂ : ∀ k, γ₂.coordinate.point (ε₂ k) = ε₂ k)
    (hss₂ : Representation.IsSemisimpleRepresentation ((pointRepresentation W.coaction).comp ε₂))
    (σ : CompactType A₂) (hσ : σ.Occurs W.coaction)
    (b₂ : (Fin σ.dim → ℂ) →ₗ⋆[ℂ] (Fin σ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hs₂ : b₂.IsSymm) (hp₂ : ∀ v, v ≠ 0 → 0 < (b₂ v v).re)
    (hi₂ : ∀ k v vector, b₂ (atPoint (ε₂ k).ofConv σ.action v)
      (atPoint (ε₂ k).ofConv σ.action vector) = b₂ v vector)
    (δP : CompactType (C ⊗[ℝ] A₂)) (hδP : IsRationalProductCompactType δ σ δP)
    (lo : letI := (I₀.selectedLevi h23).lowestType.action
      letI := (SectionThree.productLeviCompactType L.coordinates δP).action
      Hom ℂ B (Fin (I₀.selectedLevi h23).lowestType.dim → ℂ)
        (Fin (SectionThree.productLeviCompactType L.coordinates δP).dim → ℂ))
    (hlo : letI := (I₀.selectedLevi h23).lowestType.action
      letI := (SectionThree.productLeviCompactType L.coordinates δP).action
      Function.Surjective lo)
    (hweight : ∀ (γ : CompactType C) (τ : Fin rank → ℤ) (ν : Fin (n + 1) → ℤ),
      (originalNativeCompactWeightData rank).IsHighestWeight γ (τweight τ) →
      IsHorizontalTwoStrip μ ν →
      (∀ i : Fin rank, ν ⟨(positiveIndices μ).card - p + i.val, by
        have := i.isLt; omega⟩ - μ ⟨(positiveIndices μ).card - p + i.val, by
        have := i.isLt; omega⟩ = τ i - η i) →
      (∀ i, i.val < (positiveIndices μ).card - p ∨ (positiveIndices μ).card - p + rank ≤ i.val →
        ν i = μ i) →
      ∀ γP : CompactType (C ⊗[ℝ] A₂), IsRationalProductCompactType γ σ γP →
        C₀.IsLeviHighestWeight (SectionThree.productLeviCompactType L.coordinates γP)
          ((I₀.selectedLevi h23).lowestWeight +
            Sub.sub (α := C₀.Weight)
              (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))) I₀.weight))
    (hres : PrescribedTrivialLineSignConclusion δ Q η μ m p hlen) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X) := by
  obtain ⟨γ, τ, ν, B₀, _, hγ, _, _, _, hν, hdiff, hout, u, v, hu, hv⟩ := hres
  have hκ := compactOriginalRealPoints_separating_family rank
  have hr₁ (k : K) : (SympConj).coordinate.point (κ k) = κ k :=
    complexificationConjugation_fixed_realPoint k.ofConv
  obtain ⟨bδ, hsδ, hpδ, hiδ⟩ := exists_originalCompactInvariantPositiveForm δ.action
  obtain ⟨γP, hγP⟩ := exists_rationalProductCompactType κ ε₂ hκ hε₂ γ σ
  exact trivialLine_first_level_of_prescribed_product I₀ h23 H hH F hF L hQ hfin hW
    κ hκ hr₁ ε₂ hε₂ hr₂ (originalCompactRealPointRepresentation_semisimple rank (Q zeroRay).coaction)
    hss₂ δ γ σ hδ hσ bδ hsδ hpδ hiδ b₂ hs₂ hp₂ hi₂
    B₀ u v (mul_neg_of_pos_of_neg hu hv) δP γP hδP hγP lo hlo hν hμ
    (hweight γ τ ν hγ hν hdiff hout γP hγP)

end AmbientTransfer

end ClassicalFPP.SectionFour

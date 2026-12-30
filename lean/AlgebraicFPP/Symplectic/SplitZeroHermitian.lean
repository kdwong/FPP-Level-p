import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.Symplectic.SplitRetainedLowest
import ClassicalFPP.SectionFourZeroLeviForm
import ClassicalFPP.SectionFourCompactLeviRealPoints
import ClassicalFPP.SectionFourReductiveHermitianFactors
import ClassicalFPP.SectionFourCentralCutSelected

/-! Hermiticity of the retained block and existence of its central factors. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
set_option maxRecDepth 4096


private theorem form_on_hc {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀) (R : P.pairCoordinates.Presentation)
    (X : HC.{0} R.pair) (hP : P.AdjointDefinedOverReal)
    (b : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hb : b.Nondegenerate)
    (h : ∃ F : (ABPTV.inCoordinates (P := P.pairCoordinates) R X).InvariantHermitianForm
      (P.pairCoordinatesConjugation hP), F.toForm = b) :
    ∃ F : ABPTV.InvariantHermitianForm (P := P) R X, F.Nondegenerate := by
  obtain ⟨F, hF⟩ := h
  refine ⟨ABPTV.InvariantHermitianForm.ofPairForm (P := P) (ρX := R) X hP F, ?_⟩
  change F.toForm.Nondegenerate
  rw [hF]
  exact hb

open private transportForm from ClassicalFPP.SectionFourZeroLeviForm

set_option maxHeartbeats 610000 in
private theorem zero_transported {n : ℕ} (c : Fin n → ℝ) (hc : c = 0)
    (M : Representations.{0} (originalGradedLeviPair n c))
    (H : M.InvariantHermitianForm (originalGradedLeviPairConjugation n c)) :
    HasTransportedForm (originalGradedLeviPair n c) (originalSymplecticCartanPair n).pairCoordinates
      (zeroGradeCoordinateEquiv c hc) (zeroGradeLieEquiv c hc)
      (originalGradedLeviPairConjugation n c) (originalSymplecticPairConjugation n)
      (zeroGradePair_inclusion c hc) (zeroGradePair_adjoint c hc)
      (compactCoordinateAlgebraicPointsSeparate n) M H := by
  refine transportForm (originalGradedLeviPair n c) (originalSymplecticCartanPair n).pairCoordinates
    (zeroGradeCoordinateEquiv c hc) (zeroGradeLieEquiv c hc)
    (originalGradedLeviPairConjugation n c) (originalSymplecticPairConjugation n)
    (zeroGradePair_inclusion c hc) (zeroGradePair_adjoint c hc)
    (compactCoordinateAlgebraicPointsSeparate n) M ?_ ?_ H
  · subst c
    exact originalZeroLeviLieEquiv_conjugation n
  · subst c
    exact originalZeroLeviCoordinate_conjugation n

set_option maxHeartbeats 500000 in
private theorem on_transport {A g A₀ g₀ : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    (L : GKCoordinates A g) [L.Presentation] (P : CartanPair A₀ g₀)
    [R : P.pairCoordinates.Presentation] (hP : P.AdjointDefinedOverReal)
    (φ : A ≃ₐc[ℂ] (ℂ ⊗[ℝ] A₀)) (j : (ℂ ⊗[ℝ] g₀) ≃ₗ⁅ℂ⁆ g)
    (Γ : PairConjugation L)
    (hinc : ∀ D, j (P.pairCoordinates.inclusion D) = L.inclusion (coordinateTangentMap φ.toBialgHom D))
    (hadj : ∀ (k : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) z,
      j (atPoint k P.pairCoordinates.adjoint z) = atPoint (k.comp φ.toBialgHom.toAlgHom) L.adjoint (j z))
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (M : Representations.{0} L)
    (hT : (pairCoordinateTransport L P.pairCoordinates φ.toBialgHom j.toLieHom
      hinc hadj hB M).IsHarishChandra) (H : M.InvariantHermitianForm Γ) (h : H.toForm.Nondegenerate)
    (ht : HasTransportedForm L P.pairCoordinates φ j Γ (P.pairCoordinatesConjugation hP)
       hinc hadj hB M H) :
    let Y := pairCoordinateTransport L P.pairCoordinates φ.toBialgHom j.toLieHom hinc hadj hB M
    ∃ b : ABPTV.InvariantHermitianForm (P := P) R
      ⟨Y, Y.isHC_iff.mpr hT⟩,
        b.Nondegenerate := by
  intro Y
  exact form_on_hc P R ⟨Y, Y.isHC_iff.mpr hT⟩ hP H.toForm h ht

set_option maxHeartbeats 520000 in
private theorem levi_nd {n : ℕ} (c : Fin n → ℝ)
    (M : Representations.{0} (originalGradedLeviPair n c)) (hi : M.IsIrreducible)
    (H : M.InvariantHermitianForm (originalGradedLeviPairConjugation n c))
    (hH : H.toForm ≠ 0) : H.toForm.Nondegenerate :=
  Representations.InvariantHermitianForm.pair_nondegenerate_of_irreducible
    (compactLeviRealPointHom n c) (compactLeviRealPointHom_separating n c)
    (fun k ↦ compactLeviRealPointHom_fixed n c k) H hi hH

set_option maxHeartbeats 550000 in
theorem zero_hermitian {n : ℕ} (c : Fin n → ℝ) (hc : c = 0)
    (M : Representations.{0} (originalGradedLeviPair n c))
    (hM : M.IsHarishChandra) (hi : M.IsIrreducible)
    (H : M.InvariantHermitianForm (originalGradedLeviPairConjugation n c))
    (hH : H.toForm ≠ 0) :
    ∃ b : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n)
        (zeroGradeObject c hc M hM), b.Nondegenerate := by
  exact on_transport (originalGradedLeviPair n c) (originalSymplecticCartanPair n)
    (R := splitSymplecticPresentation n) (originalSymplecticCartanPair_real n)
    (zeroGradeCoordinateEquiv c hc) (zeroGradeLieEquiv c hc) (originalGradedLeviPairConjugation n c)
    (zeroGradePair_inclusion c hc) (zeroGradePair_adjoint c hc)
    (compactCoordinateAlgebraicPointsSeparate n) M (zeroGradeModule_harishChandra c hc M hM)
    H (levi_nd c M hi H hH) (zero_transported c hc M H)

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (hc : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "Q" => contentTransformParabolic n μ hμ F hm ho hc
local notation "C" => contentTransformBottomLayerCartan n μ hμ F hm ho hc
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ax" => zeroContentProductAxes c
local notation "c₁" => c ∘ (ax).symm ∘ Sum.inl
local notation "c₂" => c ∘ (ax).symm ∘ Sum.inr
local notation "h₂" => zeroContentProductAxes_zero_grading c

variable {X : HC.{0} (splitSymplecticPresentation n).pair}
variable (V : ABPTV.CorrespondingLeviDatum
    (contentTransformBottomLayerCartan n μ hμ F hm ho hc) X
   
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))))
  (S : SelectedFactors μ hμ F hm ho hc V)
local notation "Y₀" => zeroGradeObject (c₂) (h₂) S.W S.W_harishChandra
local notation "ν" => retainedRow μ F
local notation "hν" => retainedRow_antitone μ F hμ
local notation "Y" => ABPTV.inCoordinates (splitSymplecticPresentation r) (Y₀)
local notation "D₀" => originalNativeCompactWeightData r
local notation "ων" => originalNativeCompactWeight r (fun i ↦ ((ν) i : ℂ))
local notation "a₀" => contentLevelIndex c 0

theorem central_factors (hu : centralContentValue ∘ signedContent (ν) ≠ 0)
    (δ₀ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (Y).IsIrreducible)
    (hl₀ : (D₀).IsLowest (Y).coaction δ₀)
    (ht₀ : (D₀).IsHighestWeight δ₀ (ων))
    (h₂₃ : ABPTV.Theorem23Statement (originalSymplecticCartanPair r)) :
    let I := centralContentBottomLayerInput r (ν) (hν) hu (Y₀) δ₀ hY hl₀ ht₀
    Nonempty (CentralContentSelectedFactors (ν) (hν) hu (I.selectedLevi h₂₃)) := by
  intro I
  obtain ⟨H,hH⟩ := zero_hermitian (c₂) (h₂) S.W S.W_harishChandra S.W_irreducible
    S.HW S.HW_ne_zero
  obtain ⟨b,hb⟩ := (I.selectedLevi_hermiticity h₂₃).mp ⟨H,hH⟩
  exact centralContentSelectedFactors_exist (ν) (hν) hu (I.selectedLevi h₂₃) b hb

end Retained

end ClassicalFPP.SectionFour

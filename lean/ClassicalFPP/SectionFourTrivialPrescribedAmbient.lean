import ClassicalFPP.SectionFourTrivialPrescribedDetection
noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1500000

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n p r m R l b : ℕ}

local notation "rank" => r + 1
local notation "J" => Lemma47SplitBlock R l b
local notation "I" => @lemma47SplitBlockAxes R l b
local notation "K" => originalSymplecticCartanPair rank
local notation "C" => compactSymplecticCoordinateAlgebra rank
local notation "B" => symmetricMatrices (Fin rank)
local notation "Vec" δ => (Fin (δ).dim → ℂ)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin (r + 1))
  (d : Lemma47SplitBlock R l b → ℝ)
  (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => @lemma47SplitAxis rank (Fin m) J I e d
local notation "N" => lemma47SplitNormalizedData (n := rank) w
local notation "χ" t => lemma47SplitDeterminantParameters (n := rank) w d t
local notation "Std" t => (N).parameterFunctor (χ t) (K).preservesBracket
local notation "Ev" t => (N).parameterEvaluation (K).preservesBracket (χ t)

include e d hd he in
/-- Lemma 4.7 supplies the lowest compact multiplicity. The same compact
constituent detects every nonzero displacement in the moving direction. -/
theorem plateauTrivialLine_detects_prescribed_standard_with_ambient_strip
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) {E : Type} [AddCommGroup E] [Module ℂ E]
    (H : HarishChandraAction (originalSymplecticCartanPair m) E) (hH : H.IsIrreducible)
    (uH : E) (huH : uH ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m H.compactAction X uH = (((m + 1 : ℕ) : ℂ) * X.trace) • uH)
    (hlower : ∀ X : symmetricMatrices (Fin m), H.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) uH = 0)
    (δ : CompactType C) (η : Fin rank → ℤ)
    (hδ : (originalNativeCompactWeightData rank).IsHighestWeight δ
      (originalNativeCompactWeight rank (fun i ↦ (η i : ℂ))))
    (e₀ : EnlargedCompactWeight.Coordinates R l b m ≃ Fin rank)
    (hη : ∀ i, η i = (EnlargedCompactWeight.original ((m + 1 : ℕ) : ℤ) k).row (e₀.symm i))
    (hcap : η 0 ≤ (m + 1 : ℕ))
    (S : Finset (Fin b)) (a : Fin b) (ha : a ∈ S) (t : J → ℂ)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (hm : m = p - retainedNegativeCount μ p)
    (hlen : (positiveIndices μ).card - p + rank ≤ n)
    (hηshift : ∀ i : Fin rank, μ ⟨(positiveIndices μ).card - p + i.val, by
      have := i.isLt; omega⟩ = η i +
        (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
          (p - retainedNegativeCount μ p : ℕ))) :
    let F := lemma47SplitInducingCoefficient (n := rank) (m := m) (R := R) (j := l) (b := b)
      e d hd he (m + 1) k hk H.toGKModule
    let Y₀ := ((Std t).obj F)
    let c := lemma47SymmetricSquare rank
    letI := δ.action
    letI := Y₀.coaction
      ∃ (i₀ : Hom ℂ (ℂ ⊗[ℝ] C) (Vec δ) Y₀.V) (γ : CompactType C) (τ : Fin rank → ℤ) (ν : Fin n → ℤ),
        (originalNativeCompactWeightData rank).IsHighestWeight γ
          (originalNativeCompactWeight rank (fun i ↦ (τ i : ℂ))) ∧
        τ 0 ≤ (m + 1 : ℕ) + 1 ∧ IsHorizontalTwoStrip η τ ∧ IsHorizontalTwoStrip μ ν ∧
        (∀ i : Fin rank, ν ⟨(positiveIndices μ).card - p + i.val, by
            have := i.isLt; omega⟩ - μ ⟨(positiveIndices μ).card - p + i.val, by
            have := i.isLt; omega⟩ = τ i - η i) ∧
        (∀ i, i.val < (positiveIndices μ).card - p ∨ (positiveIndices μ).card - p + rank ≤ i.val →
          ν i = μ i) ∧
        letI := γ.action
        letI := compactPieriTensorCoaction δ c
        ∃ (f : Hom ℂ (ℂ ⊗[ℝ] C) (Vec γ) ((Vec δ) ⊗[ℂ] B)) (u : Vec γ),
          ∀ v : ℂ, v ≠ 0 →
            let t' := plateauTrivialLineParameters S t v
            let Y₁ := ((Std t').obj F)
            letI := Y₁.coaction
            ∃ i₁ : Hom ℂ (ℂ ⊗[ℝ] C) (Vec δ) Y₁.V,
              (∀ x, (Ev t) F (i₀ x) = (Ev t') F (i₁ x)) ∧
              ((upperTensorActionEvaluation Y₁ i₁.toLinearMap ((Ev t') F) -
                upperTensorActionEvaluation Y₀ i₀.toLinearMap ((Ev t) F)) (f u) ≠ 0) := by
  obtain ⟨i₀, γ, τ, hγ, hτ, hstrip, hdet⟩ :=
    plateauTrivialLine_detects_prescribed_algebraic_standard (r := r) (m := m) (R := R)
      (l := l) (b := b) e d hd he k hk H hH uH huH hscalar hlower δ η hδ e₀ hη hcap S a ha t
  have hcap' (i : Fin rank) : τ i ≤ (p - retainedNegativeCount μ p : ℕ) + 2 := by
    have hi := hstrip.2.1 (Fin.zero_le i)
    have ht := hτ
    rw [hm] at ht
    push_cast at ht
    omega
  obtain ⟨ν, hν, hshift, hout⟩ := plateau_restore_horizontalTwoStrip μ hμ hp η τ
    hstrip hcap' hlen hηshift
  exact ⟨i₀, γ, τ, ν, hγ, hτ, hstrip, hν, hshift, hout, hdet⟩

end ClassicalFPP.SectionFour

import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourTrivialPrescribedDetection
noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 795000

namespace ClassicalFPP.SectionFour

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterEvaluation
  OrdinaryInduction.NormalizedData.parameterFunctor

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

private theorem shifted_index_lt {j r n : ℕ} (hlen : j + r ≤ n) (i : Fin r) :
    j + i.val < n := by omega

private theorem restore_witness {T D : Type}
    {H : D → (Fin (r + 1) → ℤ) → Prop} {Q : T → D → Prop}
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (η : Fin (r + 1) → ℤ) (hm : m = p - retainedNegativeCount μ p)
    (hlen : (positiveIndices μ).card - p + (r + 1) ≤ n)
    (hη : ∀ i : Fin (r + 1), μ ⟨(positiveIndices μ).card - p + i.val, shifted_index_lt hlen i⟩ =
      η i + (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
      (p - retainedNegativeCount μ p : ℕ)))
    (h : ∃ (u : T) (γ : D) (τ : Fin (r + 1) → ℤ), H γ τ ∧ τ 0 ≤ (m + 1 : ℕ) + 1 ∧
      IsHorizontalTwoStrip η τ ∧ Q u γ) :
    ∃ (u : T) (γ : D) (τ : Fin (r + 1) → ℤ) (ν : Fin n → ℤ), H γ τ ∧
      τ 0 ≤ (m + 1 : ℕ) + 1 ∧ IsHorizontalTwoStrip η τ ∧ IsHorizontalTwoStrip μ ν ∧
      (∀ i : Fin (r + 1), ν ⟨(positiveIndices μ).card - p + i.val, shifted_index_lt hlen i⟩ -
        μ ⟨(positiveIndices μ).card - p + i.val, shifted_index_lt hlen i⟩ = τ i - η i) ∧
      (∀ i, i.val < (positiveIndices μ).card - p ∨ (positiveIndices μ).card - p + (r + 1) ≤ i.val →
         ν i = μ i) ∧ Q u γ := by
  obtain ⟨u, γ, τ, hγ, hτ, hstrip, hdet⟩ := h
  have hcap' (i : Fin (r + 1)) : τ i ≤ (p - retainedNegativeCount μ p : ℕ) + 2 := by
    have hi := hstrip.2.1 (Fin.zero_le i)
    omega
  obtain ⟨ν, hν, hshift, hout⟩ := plateau_restore_horizontalTwoStrip μ hμ hp η τ
    hstrip hcap' hlen hη
  exact ⟨u, γ, τ, ν, hγ, hτ, hstrip, hν, hshift, hout, hdet⟩

set_option maxHeartbeats 1480000 in
include e d hd he in
/-- Lemma 4.7 supplies the lowest compact multiplicity. The same compact
constituent detects every nonzero displacement in the moving direction. -/
theorem plateauTrivialLine_detects_prescribed_standard_with_ambient_strip
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (uH : H.obj.V) (huH : uH ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction X uH = (((m + 1 : ℕ) : ℂ) * X.trace) • uH)
    (hlower : ∀ X : symmetricMatrices (Fin m), H.obj.lieAction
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
      exact shifted_index_lt hlen i⟩ = η i +
        (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
          (p - retainedNegativeCount μ p : ℕ))) :
    let F := lemma47SplitInducingCoefficient (n := rank) (m := m) (R := R) (j := l) (b := b)
      e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    let Y₀ := ((Std t).obj F)
    let c := lemma47SymmetricSquare rank
    letI := δ.action
    letI := Y₀.coaction
      ∃ (i₀ : Hom ℂ (ℂ ⊗[ℝ] C) (Vec δ) Y₀.V) (γ : CompactType C) (τ : Fin rank → ℤ) (ν : Fin n → ℤ),
        (originalNativeCompactWeightData rank).IsHighestWeight γ
          (originalNativeCompactWeight rank (fun i ↦ (τ i : ℂ))) ∧
        τ 0 ≤ (m + 1 : ℕ) + 1 ∧ IsHorizontalTwoStrip η τ ∧ IsHorizontalTwoStrip μ ν ∧
        (∀ i : Fin rank, ν ⟨(positiveIndices μ).card - p + i.val, by
            exact shifted_index_lt hlen i⟩ - μ ⟨(positiveIndices μ).card - p + i.val, by
            exact shifted_index_lt hlen i⟩ = τ i - η i) ∧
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
              ((upperTensorActionEvaluation (n := rank) Y₁ i₁.toLinearMap ((Ev t') F) -
                upperTensorActionEvaluation (n := rank) Y₀ i₀.toLinearMap ((Ev t) F)) (f u) ≠ 0) := by
  exact restore_witness μ hμ hp η hm hlen hηshift
    (plateauTrivialLine_detects_prescribed_algebraic_standard (r := r) (m := m) (R := R)
      (l := l) (b := b) e d hd he k hk H hH uH huH hscalar hlower δ η hδ e₀ hη hcap S a ha t)

end ClassicalFPP.SectionFour

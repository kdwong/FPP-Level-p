import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourTrivialActualDetection
import ClassicalFPP.SectionFourLemma47OriginalMultiplicity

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

variable {r m R l b : ℕ}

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
theorem plateauTrivialLine_detects_prescribed_algebraic_standard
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
    (S : Finset (Fin b)) (a : Fin b) (ha : a ∈ S) (t : J → ℂ) :
    let F := lemma47SplitInducingCoefficient (n := rank) (m := m) (R := R) (j := l) (b := b)
      e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    let Y₀ := ((Std t).obj F)
    let c := lemma47SymmetricSquare rank
    letI := δ.action
    letI := Y₀.coaction
      ∃ (i₀ : Hom ℂ (ℂ ⊗[ℝ] C) (Vec δ) Y₀.V) (γ : CompactType C) (τ : Fin rank → ℤ),
        (originalNativeCompactWeightData rank).IsHighestWeight γ
          (originalNativeCompactWeight rank (fun i ↦ (τ i : ℂ))) ∧
        τ 0 ≤ (m + 1 : ℕ) + 1 ∧ IsHorizontalTwoStrip η τ ∧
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
  have hdim := lemma47_original_multiplicity (n := r) (m := m) (R := R) (j := l) (b := b)
    e d hd he (m + 1) (Nat.succ_pos m)
    k hk H hH uH huH hscalar hlower δ η e₀ hη hδ t
  exact plateauTrivialLine_detects_varying_upper_action (r := r) (m := m) (R := R) (l := l) (b := b)
    e d hd he k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    δ η hδ hcap S a ha t hdim

end ClassicalFPP.SectionFour

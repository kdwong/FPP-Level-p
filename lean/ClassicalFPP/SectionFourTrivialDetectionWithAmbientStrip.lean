import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.RationalComoduleHomSpace
import ClassicalFPP.SectionFourTrivialDetectedAffineFamily
import ClassicalFPP.SectionFourTrivialCompactEvaluationExtensionality

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false

open LieAlgebra WithConv Representation Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n p r m R l b : ℕ}

local notation "rank" => r + 1
local notation "I" => @lemma47SplitBlockAxes R l b
local notation "P" => originalSymplecticCartanPair rank
local notation "C" => compactSymplecticCoordinateAlgebra rank
local notation "A" => ℂ ⊗[ℝ] C
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin rank) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "K" => WithConv (C →ₐ[ℝ] ℝ)
local notation "s" => complexPointHom C
local notation "κ" c => ((pointRepresentation c).comp s)
local notation "Vec" δ => (Fin (δ).dim → ℂ)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin (r + 1))
  (d : Lemma47SplitBlock R l b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => @lemma47SplitAxis rank (Fin m) (Lemma47SplitBlock R l b) I e d
local notation "N" => lemma47SplitNormalizedData (n := rank) w
local notation "χ" t => lemma47SplitDeterminantParameters (n := rank) w d t
local notation "Std" t => (N).parameterFunctor (χ t) (P).preservesBracket
local notation "Ev" t => (N).parameterEvaluation (P).preservesBracket (χ t)

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option maxHeartbeats 1370000 in
set_option maxRecDepth 2900 in
set_option cleanup.letToHave false in
include e d hd he in
/-- The prescribed enlarged standard family has a symmetric real
direction with a nonzero coefficient from the lowest type to a
detecting compact type, and this same type gives the ambient strip. -/
theorem plateauTrivialLine_detecting_real_direction_and_ambient_strip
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
    (S : Finset (Fin b)) (a : Fin b) (ha : a ∈ S) (t : Lemma47SplitBlock R l b → ℂ)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (hm : m = p - retainedNegativeCount μ p)
    (hlen : (positiveIndices μ).card - p + rank ≤ n)
    (hηshift : ∀ i : Fin rank, μ ⟨(positiveIndices μ).card - p + i.val, by
      have := i.isLt; omega⟩ = η i +
        (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
          (p - retainedNegativeCount μ p : ℕ))) :
    let Z := lemma47SplitInducingCoefficient (n := rank) (m := m) (R := R) (j := l) (b := b)
      e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    let Y₀ := ((Std t).obj Z)
    let t' := fun v ↦ plateauTrivialLineParameters S t v
    let Y := fun v ↦ ((Std (t' v)).obj Z)
    let ev₀ : Y₀.V →ₗ[ℂ] Z.V := (Ev t) Z
    let ev : ∀ v : ℂ, (Y v).V →ₗ[ℂ] Z.V := fun v ↦ (Ev (t' v)) Z
    ∃ (γ : CompactType C) (τ : Fin rank → ℤ) (ν : Fin n → ℤ),
      (originalNativeCompactWeightData rank).IsHighestWeight γ
        (originalNativeCompactWeight rank (fun i ↦ (τ i : ℂ))) ∧
      γ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare rank)) ∧
      τ 0 ≤ (m + 1 : ℕ) + 1 ∧ IsHorizontalTwoStrip η τ ∧ IsHorizontalTwoStrip μ ν ∧
      (∀ i : Fin rank, ν ⟨(positiveIndices μ).card - p + i.val, by
          have := i.isLt; omega⟩ - μ ⟨(positiveIndices μ).card - p + i.val, by
          have := i.isLt; omega⟩ = τ i - η i) ∧
      (∀ i, i.val < (positiveIndices μ).card - p ∨ (positiveIndices μ).card - p + rank ≤ i.val →
        ν i = μ i) ∧
      PrescribedDetectedAffineFamily (r := r) (W := Z.V) Y₀ Y ev₀ ev δ γ := by
  intro Z Y₀ t' Y ev₀ ev
  have hz :=
    plateauTrivialLine_detects_prescribed_standard_with_ambient_strip (r := r) (m := m) (R := R) (l := l) (b := b) e d hd he
      k hk H hH uH huH hscalar hlower δ η hδ e₀ hη hcap S a ha t μ hμ hp hm hlen hηshift
  refine hz.elim fun i₀ h₀ ↦ h₀.elim fun γ hγ ↦ hγ.elim fun τ hτ ↦ hτ.elim fun ν hν ↦ ?_
  refine hν.2.2.2.2.2.2.elim fun f hf ↦ hf.elim fun u hdetect ↦ ?_
  have hReference : HasOriginalCompactReference (n := rank) Y₀ Y ev₀ ev :=
    plateauTrivialLine_algebraic_compact_reference e d hd he S t Z
  refine (hdetect 1 one_ne_zero).elim fun i₁ hi ↦ ?_
  have hInjective (j₀ j₁ : homSpace δ.action (Y 1).coaction)
      (hj : ∀ x, ev 1 (j₀ x) = ev 1 (j₁ x)) : j₀ = j₁ :=
    (N).parameterEvaluationCompactHom_ext (P).preservesBracket (χ (t' 1)) Z
      (lemma47_original_parabolic_compact_tangent_span rank w) δ.action j₀ j₁ hj
  have hDetection :=
    prescribedDetectedAffineFamily_of_reference Y₀ Y ev₀ ev δ γ hReference i₀ i₁ hi.1 hInjective f u hi.2
  exact ⟨γ, τ, ν, hν.1, hDetection.1, hν.2.1, hν.2.2.1, hν.2.2.2.1, hν.2.2.2.2.1,
    hν.2.2.2.2.2.1, hDetection.2⟩

end ClassicalFPP.SectionFour

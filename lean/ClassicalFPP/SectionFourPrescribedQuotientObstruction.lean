import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourTrivialLineDeformation

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFour

set_option allowUnsafeReducibility true in
attribute [local irreducible] prescribedComplementaryStandardModule prescribedWallRelativeStandardModule
  prescribedWallRestrictionMap lemma47SplitInducingCoefficient OrdinaryInduction.NormalizedData.parameterFunctor
  PrescribedTwoLineLowestNormalization PrescribedEndLowestNormalization PrescribedPlaneLowestNormalization

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n p r m R l b : ℕ}

local notation "rank" => r + 1
local notation "I" => @lemma47SplitBlockAxes R l b
local notation "J" => Lemma47SplitBlock R l b
local notation "C" => compactSymplecticCoordinateAlgebra rank
local notation "Cℂ" => ℂ ⊗[ℝ] C
local notation "P" => originalSymplecticCartanPair rank
local notation "K" => WithConv (C →ₐ[ℝ] ℝ)
local notation "κ" => complexPointHom C
local notation "ρ" c => ((pointRepresentation c).comp κ)
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin rank) ℝ
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)

set_option maxHeartbeats 1250000 in
set_option maxRecDepth 2400 in
/-- An irreducible family containing the stated compact type cannot be
substituted for the prescribed quotient solely on the basis of occurrence.
The signs in the conclusion exclude every one-dimensional initial term. -/
theorem PrescribedTrivialLineSignConclusion.finrank_ne_one
    {δ : CompactType C} {Q : Ray → Representations (P).pairCoordinates}
    {η : Fin rank → ℤ} {μ : Fin n → ℤ}
    {hlen : (positiveIndices μ).card - p + rank ≤ n}
    (h : PrescribedTrivialLineSignConclusion δ Q η μ m p hlen) :
    Module.finrank ℂ (Q zeroRay).V ≠ 1 := by
  obtain ⟨_, _, _, F, _, _, _, _, _, _, _, _, u, v, hu, hv⟩ := h
  intro hdim
  have hne : (u : (Q zeroRay).V) ≠ 0 := by
    intro hz
    simp [hz] at hu
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (u : (Q zeroRay).V) hne).mp hdim (v : (Q zeroRay).V)
  rw [← ha, map_smul, map_smulₛₗ F.toForm, LinearMap.smul_apply] at hv
  change (a * (conj a * F.toForm u u)).re < 0 at hv
  rw [← mul_assoc, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hv
  exact (mul_nonneg (Complex.normSq_nonneg a) hu.le).not_gt hv

local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) («I» := Fin (r + 1))
local notation "τweight" τ => originalNativeCompactWeight rank (fun i ↦ (τ i : ℂ))

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin (r + 1))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2400 in
/-- The prescribed intertwining data in Proposition 4.10 impose a genuine
restriction on the selected family even under the separation inequalities. -/
theorem prescribedKnappStein_initial_finrank_ne_one
    (k : Fin R → ℕ) (hk₂ : ∀ i, 2 ≤ k i)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (hHpos : ABPTV.IsUnitarizable (splitSymplecticPresentation m) H)
    (uH : H.obj.V) (huH : uH ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction X uH = (((m + 1 : ℕ) : ℂ) * X.trace) • uH)
    (hlower : ∀ X : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) uH = 0)
    (δ : CompactType C) (η : Fin rank → ℤ)
    (hδ : (originalNativeCompactWeightData rank).IsHighestWeight δ (τweight η))
    (e₀ : EnlargedCompactWeight.Coordinates R l b m ≃ Fin rank)
    (hη : ∀ i, η i = (EnlargedCompactWeight.original ((m + 1 : ℕ) : ℤ) k).row (e₀.symm i))
    (S : Finset (Fin b)) (a : Fin b) (ha : a ∈ S) (t : J → ℂ)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (hm : m = p - retainedNegativeCount μ p)
    (hlen : (positiveIndices μ).card - p + rank ≤ n)
    (hηshift : ∀ i : Fin rank, μ ⟨(positiveIndices μ).card - p + i.val, by
      have := i.isLt; omega⟩ = η i +
        (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
          (p - retainedNegativeCount μ p : ℕ)))
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hmℓ : (m : ℝ) ≤ ℓ)
    (hmoving : ∀ i ∈ S, h ≤ (t (.inr (.inr i))).re)
    (hplane : ∀ i, |(t (.inl i)).re| + ((k i : ℝ) - 1) / 2 ≤ ℓ)
    (hsign : ∀ i, |(t (.inr (.inl i))).re| ≤ ℓ)
    (hfixed : ∀ i ∉ S, |(t (.inr (.inr i))).re| ≤ ℓ)
    (ht : ∀ i, conj (t i) = t i)
    (Q : Ray → Representations (P).pairCoordinates)
    (hQ : ∀ v, (Q v).IsIrreducible)
    (hlowest : ∀ v, δ.Occurs (Q v).coaction)
    (hfin : HasFiniteMultiplicities (Q zeroRay).coaction)
    (hKS : ∀ (d : J → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
      (s : ComplementaryWallSequence (lemma47SplitAxis I e d) (S.map (plateauTrivialLineAxis e)))
      (href : ∀ i j : Fin rank ⊕ Fin rank,
        w (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) i < w (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) j →
          w (lemma47SplitAxis I e d) i < w (lemma47SplitAxis I e d) j),
      let hk : ∀ i, 0 < k i := fun i ↦ lt_of_lt_of_le (by decide) (hk₂ i)
      Nonempty (PrescribedTrivialLineKnappSteinData e d hd he S k t s href
        (lemma47SplitInducingCoefficient e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)) δ Q)) :
    Module.finrank ℂ (Q zeroRay).V ≠ 1 := by
  exact (proposition410_trivialLine_algebraic e k hk₂ H hH hHpos uH huH hscalar hlower
    δ η hδ e₀ hη S a ha t μ hμ hp hm hlen hηshift ℓ h hℓ hgap hmℓ hmoving hplane hsign
    hfixed ht Q hQ hlowest hfin hKS).finrank_ne_one

end ClassicalFPP.SectionFour

import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourTrivialPrescribedKnappSteinData
import ClassicalFPP.SectionFourTrivialLineDeformationTransfer
import ClassicalFPP.SectionFourTrivialPrescribedEndInjectivity
import ClassicalFPP.SectionFourTrivialPrescribedPlaneInjectivity
import ClassicalFPP.SectionFourTrivialPrescribedTwoLineInjectivity

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFour

open private prescribedComplementaryNativeStage from
  ClassicalFPP.SectionFourTrivialPrescribedStageModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedComplementaryNativeStage
  prescribedComplementaryStandardModule prescribedComplementaryNativeEvaluation

open private prescribedWallEvaluatedStandard from
  ClassicalFPP.SectionFourTrivialPrescribedWallModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallEvaluatedStandard evaluatedNormalizedInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallRelativeEvaluation prescribedWallRestrictionMap


set_option allowUnsafeReducibility true in
attribute [local irreducible] lemma47SplitInducingCoefficient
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

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin (r + 1))
    (d : Lemma47SplitBlock R l b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) («I» := Fin (r + 1))
local notation "MovingAxes" => S.map (plateauTrivialLineAxis e)
local notation "N" => (complementaryWallTimes x MovingAxes).card
local notation "sidx" j => (Option.some (α := Fin (N + 1)) j)
local notation "τweight" τ => originalNativeCompactWeight rank (fun i ↦ (τ i : ℂ))
local notation "SympConj" => originalSymplecticPairConjugation rank

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3200 in
/-- Deformation and ambient strip for the prescribed enlarged standard
modules. The intermediate ranks and the adjacent maps refer to the
same normalized family, and its long image is the specified quotient. -/
theorem plateauTrivialLine_algebraic_deformation_and_strip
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
    (hcap : η 0 ≤ (m + 1 : ℕ))
    (a : Fin b) (ha : a ∈ S) (t : J → ℂ)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (hm : m = p - retainedNegativeCount μ p)
    (hlen : (positiveIndices μ).card - p + rank ≤ n)
    (hηshift : ∀ i : Fin rank, μ ⟨(positiveIndices μ).card - p + i.val, by
      have := i.isLt; omega⟩ = η i +
        (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
          (p - retainedNegativeCount μ p : ℕ)))
    (s : ComplementaryWallSequence x MovingAxes)
    (href : ∀ i j : Fin rank ⊕ Fin rank,
      w (trivialLineMovingGrading MovingAxes) i < w (trivialLineMovingGrading MovingAxes) j → w x i < w x j)
    (hwalls : ∀ i : Fin N, ∃ α : ComplementaryRootSignature J,
      α.Valid (prescribedWallMovingBlocks (R := R) (j := l) S) ∧
      (∀ u z : Fin rank ⊕ Fin rank, (w (s.descendingFlag i.castSucc) u <
        w (s.descendingFlag i.castSucc) z ∧ w (s.descendingWall i) u = w (s.descendingWall i) z) ↔
        α.Crosses (prescribedWallLabel e u) (prescribedWallLabel e z)) ∧
      ∀ v ≥ (0 : ℝ), α.activeThreshold m k <
        (α.activeParameter (plateauTrivialLineParameters S t (v : ℂ))).re)
    (Q : Ray → Representations (P).pairCoordinates)
    (hQ : ∀ v, (Q v).IsIrreducible)
    (hlowest : ∀ v, δ.Occurs (Q v).coaction) :
    let hk : ∀ i, 0 < k i := fun i ↦ lt_of_lt_of_le (by decide) (hk₂ i)
    let Z := lemma47SplitInducingCoefficient e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    PrescribedTrivialLineKnappSteinData e d hd he S k t s href Z δ Q →
    HasFiniteMultiplicities (Q zeroRay).coaction →
    (∀ i, conj (t i) = t i) → PrescribedTrivialLineSignConclusion δ Q η μ m p hlen := by
  intro hk Z A hfin ht
  refine plateauTrivialLine_signs_of_adjacent_injective e d hd he S
    k hk₂ H hH hHpos uH huH hscalar hlower δ η hδ e₀ hη hcap a ha t
    μ hμ hp hm hlen hηshift s href Q hQ hlowest A.deformation ?_ hfin ht
  intro γ τ hτ hocc hbd _ v i
  let F := A.deformation.family
  let hreg := A.deformation.adjacentRegular
  let hKS := A.adjacent
  obtain ⟨α,hα,hcross,hgap⟩ := hwalls i
  have hlocal := hKS v i
  obtain ⟨T,hSquare,hNorm⟩ := hlocal
  have hηdom := originalCompactType_highestWeight_antitone δ η hδ
  have hτdom := originalCompactType_highestWeight_antitone γ τ hτ
  have hcap' (j : Fin rank) : τ j ≤ ((m + 1 : ℕ) : ℤ) + 1 :=
    (hτdom (Fin.zero_le j)).trans hbd
  let A := F.operator v (sidx i.castSucc) (sidx i.succ) (hreg v _ _ (Nat.le_succ i.val))
  change Function.Injective (Representations.compactMultiplicityMap κ (ρ γ.action) A)
  refine prescribedWall_adjacent_injective_of_end_and_plane e d hd he S s href i t (v.val : ℂ)
    α hα hcross (m + 1) (Nat.succ_pos m) k hk (hgap v.val v.property)
    H hH uH huH hscalar hlower δ γ η τ e₀ hη hηdom hτdom hcap' hδ hτ hocc A T (fun u ↦ hSquare u) ?_ ?_ ?_
  · rintro p hp rfl hparam
    exact prescribedEndWall_adjacent_injective e d hd he S s href i t (v.val : ℂ) p
      hcross hparam k hk H hH uH huH hscalar hlower δ γ η τ e₀ hη hηdom hτdom hcap'
      hδ hτ hocc A T (fun u ↦ hSquare u) (hNorm.endWall p hp hcross)
  · rintro p hp q₀ sgn rfl hparam
    exact prescribedPlaneLineWall_adjacent_injective e d hd he S s href i t (v.val : ℂ)
      q₀ p sgn hcross (m + 1) (Nat.succ_pos m) k hk (hk₂ q₀) hparam
      H hH uH huH hscalar hlower δ γ η τ e₀ hη hηdom hτdom hcap'
      hδ hτ hocc A T (fun u ↦ hSquare u) (hNorm.planeWall p hp q₀ sgn hcross)
  · intro p hp q₀ sgn hne hs
    have htwo := hNorm.twoLineWall p hp q₀ sgn hne (fun u z ↦ (hcross u z).trans (hs _ _))
    exact htwo

set_option maxHeartbeats 1860000 in
set_option maxRecDepth 2400 in
/-- Proposition 4.10 for the enlarged trivial-line datum. The numerical
separation inequalities determine a sequence of complementary walls above
the three rank-one thresholds. The prescribed quotient is kept fixed in
this choice of walls. -/
theorem proposition410_trivialLine_algebraic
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
    PrescribedTrivialLineSignConclusion δ Q η μ m p hlen := by
  have hcap : η 0 ≤ (m + 1 : ℕ) := by
    rw [hη]
    rcases e₀.symm 0 with ((i | i) | ((i | i) | i)) <;>
      simp [EnlargedCompactWeight.row, EnlargedCompactWeight.original] <;> omega
  obtain ⟨d, hd, he, href, s, hwalls⟩ := exists_prescribedDescendingWallParameters e S
    ⟨a, ha⟩ k t ℓ h hℓ hgap hmℓ hmoving hplane hsign hfixed
  obtain ⟨A⟩ := hKS d hd he s href
  exact plateauTrivialLine_algebraic_deformation_and_strip e d hd he S
    k hk₂ H hH hHpos uH huH hscalar hlower δ η hδ e₀ hη hcap a ha t
    μ hμ hp hm hlen hηshift s href hwalls Q hQ hlowest A hfin ht

end ClassicalFPP.SectionFour

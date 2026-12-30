import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourPrescribedRelativeOperators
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
/-- Proposition 4.10 along one separated ordering. The ambient comparison
identities, composition law and identification of the irreducible image
follow from the indicated local operators and quotient criterion. -/
theorem plateauTrivialLine_of_relative_operators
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
    ∀ (M : prescribedIntermediateLocalStandard e d hd he S s href Z false t 0 ⟶
      prescribedIntermediateLocalStandard e d hd he S s href Z true t 0)
      (T : ∀ v : Ray, ∀ i : Fin N,
        prescribedWallRelativeStandardModule e d hd he S s href Z i false t (v.val : ℂ) ⟶
        prescribedWallRelativeStandardModule e d hd he S s href Z i true t (v.val : ℂ)),
    (∀ (v : Ray) (i : Fin N),
      PrescribedAdjacentLowestNormalization e d hd he S s href Z i t (v.val : ℂ) k (T v i)) →
    ∀ q : ∀ v : Ray, prescribedComplementaryStandardModule e d hd he S s href Z t (v.val : ℂ) none ⟶ Q v,
    (∀ v, Function.Surjective (Representations.linearMap (q v))) →
    (∀ v, prescribedInducedProduct e d hd he S t s href Z M T v ≠ 0) →
    (∀ v, (Representations.linearMap (q v)).ker ≤
      (Representations.linearMap (prescribedInducedProduct e d hd he S t s href Z M T v)).ker) →
    HasFiniteMultiplicities (Q zeroRay).coaction →
    (∀ i, conj (t i) = t i) → PrescribedTrivialLineSignConclusion δ Q η μ m p hlen := by
  intro hk Z M T hn q hq hne hker hfin ht
  have hcap : η 0 ≤ (m + 1 : ℕ) := by
    rw [hη]
    rcases e₀.symm 0 with ((i | i) | ((i | i) | i)) <;>
      simp [EnlargedCompactWeight.row, EnlargedCompactWeight.original]
  obtain ⟨A⟩ := prescribedKnappStein_of_relative_operators e d hd he S t s href Z
    k δ Q hQ hlowest M T hn q hq hne hker
  exact plateauTrivialLine_algebraic_deformation_and_strip e d hd he S
    k hk₂ H hH hHpos uH huH hscalar hlower δ η hδ e₀ hη hcap a ha t
    μ hμ hp hm hlen hηshift s href hwalls Q hQ hlowest A hfin ht

end ClassicalFPP.SectionFour

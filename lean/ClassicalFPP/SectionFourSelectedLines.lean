import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.Symplectic.Form
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourOriginalCompactWeightData
import ClassicalFPP.SectionFourOriginalCompactRationality
import ClassicalFPP.SectionFourOriginalCompactRealConjugation
import ClassicalFPP.SectionFourPairFormScaling
import ClassicalFPP.HarishChandraForms
import ClassicalFPP.SectionThreeDeformation
import ClassicalFPP.SectionFourTrivialLineDeformation
import ClassicalFPP.SectionFourLemma44Statement
import ClassicalFPP.SectionFourOrdinaryFactorExponents
import ClassicalFPP.SectionFourCentralZeroFineClassification
import ClassicalFPP.SectionFourCentralDualCompactTypes
import ClassicalFPP.SectionFourCentralCutPositive
import ClassicalFPP.SectionFourAdaptedLeviForm
import ClassicalFPP.SectionFourZeroGradeTransport
import ClassicalFPP.SectionFourNativeGap
import ClassicalFPP.SectionFourProposition43Theorem

/-! The first noncompact level and the ordinary lines selected in Proposition 4.5. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

section
open AlgebraicGeometry CategoryTheory Langlands.AlgebraicGeometry RationalComodule
open scoped CategoryTheory.MonObj

variable {n : ℕ}
local notation "D" => originalNativeCompactWeightData n
local notation "A" => compactSymplecticCoordinateAlgebra n

local notation "G" => Spec (CommRingCat.of A)
local notation "K" => Langlands.AlgebraicGeometry.points ℝ G ℝ
local notation "ε" => CompactRealPoints.pointHom A
local notation "φ" => (Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)).symm

private local instance : TopologicalSpace K := realPointsTopology G
private local instance : T2Space K := realPoints_t2Space G
private local instance : IsTopologicalGroup K := realPoints_isTopologicalGroup («G» := G)
private local instance : CompactSpace K := compactSpace_originalCompactRealPoints n
private local instance : MeasurableSpace K := borel K
private local instance : BorelSpace K := ⟨rfl⟩

private theorem separates : SeparatingPointFamily (fun k ↦ (ε k).ofConv) := by
  intro a b h
  apply compactOriginalRealPoints_separating n
  intro k
  have hk := h ((φ).symm (WithConv.toConv k))
  change complexPoint A (φ ((φ).symm (WithConv.toConv k))).ofConv a =
    complexPoint A (φ ((φ).symm (WithConv.toConv k))).ofConv b at hk
  simpa only [MulEquiv.apply_symm_apply] using hk

variable {X : HC.{0} (splitSymplecticPresentation n).pair}

/-- Hypothesis 2.2 after changing the real scalar of the original form. -/
theorem original_positive_of_not_indefinite (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (hH : H.Nondegenerate)
    (hn : ¬ IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation n) D X)) :
    ∃ F : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X, F.Nondegenerate ∧ F.PositiveOnFirstNoncompactLevel D := by
  let := Module.restrictScalars ℝ ℂ X.obj.V
  let := IsScalarTower.restrictScalars ℝ ℂ X.obj.V
  obtain ⟨a, ha, hp⟩ := H.firstNoncompactLevel_positive_after_rescaling ε separates
    (fun k ↦ (φ k).ofConv) (fun _ ↦ rfl) (CompactRealPoints.continuous_evaluation A) hH D hn
  let b := H.toPairForm X (originalSymplecticCartanPair_real n)
    (compactOriginalRealPoints_separating n)
  exact ⟨ABPTV.InvariantHermitianForm.ofPairForm X (originalSymplecticCartanPair_real n)
    (pairFormRealScale b a), pairFormRealScale_nondegenerate b ha hH, hp⟩

/-- Opposite signs on an actual lowest type and a neighbour for any
invariant form give both signs for the given nondegenerate form. -/
theorem original_first_level_of_pair_signs (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (hH : H.Nondegenerate)
    {δ : CompactType A} {τ : CompactType A} (hδ : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ) (hτ : (D).IsNeighbor δ τ)
    (F : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).InvariantHermitianForm (originalSymplecticPairConjugation n))
    (u : δ.isotypic (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction) (v : τ.isotypic (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction)
    (hu : 0 < (F.toForm u u).re) (hv : (F.toForm v v).re < 0) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation n) D X) := by
  let b := ABPTV.InvariantHermitianForm.ofPairForm X (originalSymplecticCartanPair_real n) F
  have hb : b.toForm ≠ 0 := fun h ↦ by
    change 0 < (b.toForm u u).re at hu
    simp [h] at hu
  have hne : H.toForm ≠ 0 := by
    let _ : Nontrivial X.obj.V := hX.1
    obtain ⟨w, hw⟩ := exists_ne (0 : X.obj.V)
    exact fun h ↦ hw (hH.1 w (by simp [h]))
  obtain ⟨a, ha, he⟩ := b.exists_nonzero_real_scalar ε separates (fun k ↦ (φ k).ofConv)
    (fun _ ↦ rfl) H (CompactRealPoints.continuous_evaluation A) hX hb hne
  refine SectionThree.indefiniteOn_of_scaled_witnesses b.toForm H.toForm LinearMap.id _ a ha
    u v (ABPTV.isotypic_le_firstLevel (splitSymplecticPresentation n) X D hδ (.inl rfl) u.property)
    (ABPTV.isotypic_le_firstLevel (splitSymplecticPresentation n) X D hδ (.inr hτ) v.property) hu hv ?_ ?_ <;>
    simp [he, Complex.mul_re]

end

section
open Representation TauCeti.Comodule RationalComodule
open scoped ComplexConjugate

/-- The indices, nonnegative exponents and sign set of an ordinary datum. -/
structure OrdinaryLines where
  ι : Type
  x : ι → ℝ
  sign : Finset ι

def OrdinaryLines.SignMoves (L : OrdinaryLines) (h : ℝ) : Prop := ∃ i ∈ L.sign, h ≤ L.x i

end

section
/-- The ordinary realization in the two cases of `CentralMovingSignChoice`,
with its exponents and sign subset retained. -/
def NormalLines {r : ℕ}
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (η : Fin r → ℤ) (hη : Antitone η) (L : OrdinaryLines) : Prop :=
  ∃ (s j b : ℕ) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1),
  if hp : 0 < s then
    let hs : 2 * s ≤ r := by omega
    let G := centralOriginalCartanGeometry s hs hp η hη hlen hform
    ∃ (J : OrdinaryInduction.SRV.InductionGeometry G
        (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
        (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η)),
      letI := J.leviPresentation
      letI := J.cartanPresentation
      ∃
      (Z : Representations.{0} J.leviPair)
      (S : Finset (centralOrdinaryLineIndices (n := r) s)) (ν : Module.Dual ℂ G.splitSpace),
      (centralOriginalInductionGeometry s hs hp η hη hlen hform).SameCompactRestrictions J ∧
      J.IsDominant ν ∧ S.card = j ∧
      (∀ (x : G.splitSpace) (x₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
        x.val.val = (1 : ℂ) ⊗ₜ[ℝ] x₀ → (ν x).im = 0) ∧
      (∀ k, 0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν k) ∧
      Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
        (OrdinaryInduction.LinearLeviCoordinates.plane
          (fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q})
          (centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform)
          (centralLinearLeviCoordinates s hs hp η hη hlen hform))
        (centralLinearLeviCoordinates s hs hp η hη hlen hform).compact
        (centralOrdinarySubsetSign s hs S)) ∧
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) (J.data.ordinaryFrom Z ν) ∧
      L = ⟨centralOrdinaryLineIndices (n := r) s, fun i ↦ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val, S⟩
  else
    ∃ (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ (Fin r → ℂ)),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
        ((originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) ν) ∧
      L = ⟨Fin r, fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re, S.val⟩

def OrientedLines {r : ℕ}
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (η : Fin r → ℤ) (hη : Antitone η) (L : OrdinaryLines) : Prop :=
  NormalLines Y η hη L ∨
    NormalLines (centralDualObject r Y) (dualWeight η) (dualWeight_antitone η hη) L

variable {n : ℕ}
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "A" => compactSymplecticCoordinateAlgebra n
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Ordinary data of the original module if the central interval is
everything, and of its selected central tensor factor otherwise.
The relation $R$ specifies whether the compact row is already oriented. -/
def SelectedLines (μ : Fin n → ℤ) (hμ : Antitone μ) (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType A) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hδ : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hw : (D).IsHighestWeight δ (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (h23 : ABPTV.Theorem23Statement P) (L : OrdinaryLines)
    (R : ∀ r : ℕ, HC.{0} (splitSymplecticPresentation r).pair →
      (η : Fin r → ℤ) → Antitone η → OrdinaryLines → Prop := fun r ↦ @OrientedLines r) : Prop :=
  let c := centralContentValue ∘ signedContent μ
  if hc : c ≠ 0 then
    let I := centralContentBottomLayerInput n μ hμ hc X δ hX hδ hw
    let Q := centralContentParabolic n μ hμ hc
    let C := centralContentBottomLayerCartan n μ hμ hc
    let d := c ∘ (zeroContentProductAxes c).symm ∘ Sum.inr
    ∃ S : LeviTensorFactors c (zeroContentProductAxes c)
        (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij))
        (Q.leviPairConjugation C.realAdjoint) (I.selectedLevi h23).inducing,
      R _ (zeroGradeObject d (zeroContentProductAxes_zero_grading c)
        S.W S.W_harishChandra) (centralContentFactorWeight μ) (centralContentFactorWeight_antitone μ hμ) L
  else R _ X μ hμ L

end

end ClassicalFPP.SectionFour

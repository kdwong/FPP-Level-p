import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourEnlargedIntertwiners
import ClassicalFPP.SectionFourPrescribedQuotients

noncomputable section
open Langlands.HarishChandra

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {r : ℕ}
local notation "Ax" => Fin (r + 1) ⊕ Fin (r + 1)
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin (r + 1))
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie (r + 1) a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie (r + 1) a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair (r + 1)

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (r + 1))
local notation "E" => symplecticComplexification (I := Fin (r + 1))
local notation "P" => (originalSymplecticCartanPair (r + 1)).pairCoordinates
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)
local notation "axes" e:max S:max => (Finset.map (plateauTrivialLineAxis e) S)
local notation "slopes" e:max S:max => (trivialLineMovingGrading (axes e S))
local notation "orig" e:max d:max => (lemma47SplitAxis I e d)
local notation "Refines" e:max d:max S:max => (∀ a c : Ax,
  w (slopes e S) a < w (slopes e S) c → w (orig e d) a < w (orig e d) c)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1))
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin (r + 1) ⊕ Fin (r + 1),
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (t : Lemma47SplitBlock R j b → ℂ) (ht : ∀ i, conj (t i) = t i)
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (hk₂ : ∀ i, 2 ≤ k i)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (hHpos : ABPTV.IsUnitarizable (splitSymplecticPresentation m) H)
    (uH : H.obj.V) (huH : uH ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction X uH = (((m + 1 : ℕ) : ℂ) * X.trace) • uH)
    (hlower : ∀ X : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) uH = 0)

local notation "Z" => (lemma47SplitInducingCoefficient e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H))
local notation "x" => (orig e d)
local notation "N" => (complementaryWallTimes x (axes e S)).card
local notation "Flag" => Option (Fin (N + 1))
local notation "Ray" => Set.Ici (0 : ℝ)

local notation:max "V" v:arg =>
  lemma47SplitStandardModule e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    (plateauTrivialLineParameters S t ((v : Ray).val : ℂ))

variable (δ : CompactType (compactSymplecticCoordinateAlgebra (r + 1))) (η : Fin (r + 1) → ℤ)
    (hδ : (originalNativeCompactWeightData (r + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (r + 1) (fun i ↦ (η i : ℂ))))
    (e₀ : EnlargedCompactWeight.Coordinates R j b m ≃ Fin (r + 1))
    (hη : ∀ i, η i = (EnlargedCompactWeight.original ((m + 1 : ℕ) : ℤ) k).row (e₀.symm i))

local notation "o" => (⟨0, le_refl (0 : ℝ)⟩ : Ray)
local notation "D" => originalNativeCompactWeightData (r + 1)
local notation "V₀" => lemma47SplitStandardModule e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H) t

set_option maxHeartbeats 1600000

theorem enlarged_initial_module : V o = V₀ := by
  apply congrArg (lemma47SplitStandardModule e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H))
  funext i
  rcases i with i | i | i <;> simp [plateauTrivialLineParameters]

include hH hHpos huH hscalar hlower hk₂ ht s href in
/-- Existence at the initial point when lowestness is specified
on the full standard representation. -/
theorem enlarged_initial_quotient
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (ord : PrescribedRayOrder e d S t)
    (hδ₀ : (D).IsLowest (V₀).coaction δ) :
    ∃ (Q : Representations.{0} P) (q : V₀ ⟶ Q), Function.Surjective (Representations.linearMap q) ∧
      Q.IsIrreducible ∧ HasFiniteMultiplicities Q.coaction ∧ (D).IsLowest Q.coaction δ := by
  have hZ := DiscreteSplitFibre.symplectic e d hd he (m + 1) (Nat.lt_succ_self m)
    (m + 1) k hk hk₂ H hH hHpos uH huH hscalar hlower
  let K' := Classical.choice (prescribed_normalized_values (hIntegrals := hIntegrals) e d hd he S s href Z t ht hZ)
  let U' := Classical.choice (PrescribedRayOrder.zero_stage (hd := hd) (he := he)
    (s := s) (href := href) («Z» := Z) (ht := ht) ord)
  have heq := enlarged_initial_module e d hd he S t k hk H
  rw [← heq] at hδ₀ ⊢
  exact initial_prescribed_quotient (hSplitImage := hSplitImage) ord K' U' hZ δ hδ₀

include hH hHpos huH hscalar hlower hk₂ ht hδ hη in
/-- Prescribe just the initial Langlands quotient, with its
specified lowest compact type. The continuation along the ray,
the quotient maps, admissibility, and all the intertwiners are
conclusions. At zero the continuation equals the given module. -/
theorem enlarged_langlands_family
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (ord : PrescribedRayOrder e d S t)
    (Q₀ : Representations.{0} P) (hQ₀ : Q₀.IsIrreducible) (hδ₀ : (D).IsLowest Q₀.coaction δ)
    (q₀ : V₀ ⟶ Q₀) (hq₀ : Function.Surjective (Representations.linearMap q₀)) :
    ∃ (Q : Ray → Representations.{0} P) (q : ∀ v, V v ⟶ Q v), Q o = Q₀ ∧
      (∀ v, Function.Surjective (Representations.linearMap (q v))) ∧
      (∀ v, (Q v).IsIrreducible) ∧ (∀ v, HasFiniteMultiplicities (Q v).coaction) ∧
      (∀ v, (D).IsLowest (Q v).coaction δ) ∧
      Nonempty (PrescribedTrivialLineKnappSteinData e d hd he S k t s href Z δ Q) := by
  have hZ := DiscreteSplitFibre.symplectic e d hd he (m + 1) (Nat.lt_succ_self m)
    (m + 1) k hk hk₂ H hH hHpos uH huH hscalar hlower
  let K' := Classical.choice (prescribed_normalized_values (hIntegrals := hIntegrals) e d hd he S s href Z t ht hZ)
  let U' := Classical.choice (PrescribedRayOrder.zero_stage (hd := hd) (he := he)
    (s := s) (href := href) («Z» := Z) (ht := ht) ord)
  have hq : ∃ q : V o ⟶ Q₀, Function.Surjective (Representations.linearMap q) := by
    rw [enlarged_initial_module e d hd he S t k hk H]
    exact ⟨q₀, hq₀⟩
  obtain ⟨Q, q, eq, hs, hQ, ha, hL⟩ :=
    extend_prescribed_quotient (hSplitImage := hSplitImage) ord K' U' hZ δ hQ₀ hδ₀ hq.choose hq.choose_spec
  exact ⟨Q, q, eq, hs, hQ, ha, hL,
    enlarged_prescribed_intertwiners
      (hRelScalar := hRelScalar) (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) e d hd he S s href t ht k hk hk₂ H hH hHpos
      uH huH hscalar hlower δ η hδ e₀ hη ord Q hQ (fun v ↦ (hL v).1) q hs⟩

end ClassicalFPP.SectionFour

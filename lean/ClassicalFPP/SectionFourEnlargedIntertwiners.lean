import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourPrescribedFactors
import ClassicalFPP.SectionFourEnlargedRelativeNormalization
import ClassicalFPP.SectionFourLemma47OriginalMultiplicity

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

set_option maxHeartbeats 1600000 in
include hH hHpos huH hscalar hlower hk₂ ht hδ hη in
/-- Prescribed intertwiners for the enlarged inducing representation.
The quotient map has source the ordered standard module with the
displayed determinant parameters. The occurrence of the compact
type in this quotient selects the same summand along the ray.
The resulting long map has the kernel of the given quotient map. -/
theorem enlarged_prescribed_intertwiners
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (ord : PrescribedRayOrder e d S t)
    (Q : Ray → Representations.{0} P)
    (hQ : ∀ v, (Q v).IsIrreducible) (hocc : ∀ v, δ.Occurs (Q v).coaction)
    (q : ∀ v, V v ⟶ Q v) (hq : ∀ v, Function.Surjective (Representations.linearMap (q v))) :
    Nonempty (PrescribedTrivialLineKnappSteinData e d hd he S k t s href Z δ Q) := by
  have hZ := DiscreteSplitFibre.symplectic e d hd he (m + 1) (Nat.lt_succ_self m)
    (m + 1) k hk hk₂ H hH hHpos uH huH hscalar hlower
  have hm (v : Ray) := lemma47_original_multiplicity e d hd he (m + 1) (Nat.succ_pos m)
    k hk H hH uH huH hscalar hlower δ η e₀ hη hδ
    (plateauTrivialLineParameters S t (v.val : ℂ))
  exact prescribed_family_from_relative_normalizations
    (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) (hd := hd) (he := he)
    (s := s) (href := href) («Z» := Z) (ht := ht) ord hZ k δ Q hQ hocc hm q hq
    (prescribed_enlarged_normalization (hRelScalar := hRelScalar) e d hd he S s href t ht k hk hk₂ H hH hHpos
      uH huH hscalar hlower ord)

end ClassicalFPP.SectionFour

import ClassicalFPP.SectionFourTrivialPrescribedIntermediateSourceNaturality
import ClassicalFPP.SectionFourTrivialPrescribedIntermediateTwist
import ClassicalFPP.SectionFourTrivialPrescribedIntermediateAmbient
import ClassicalFPP.SectionFourTrivialIntermediateComparison

noncomputable section

set_option quotPrecheck false

open LieAlgebra Representation Langlands.RealCoveringGroups CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

set_option allowUnsafeReducibility true in
attribute [local irreducible] prescribedComplementaryStandardModule prescribedIntermediateLocalStandard
  prescribedIntermediateRestriction prescribedIntermediateAmbientShift prescribedIntermediateLocalShift
  prescribedIntermediateAmbientEvaluation prescribedIntermediateLocalEvaluation prescribedFineCoefficient
  prescribedIntermediateTwistedOperator

variable {n m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "C" => compactSymplecticCoordinateAlgebra n
local notation "P" => originalSymplecticCartanPair n
local notation:max "B" x:arg => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation:max "L" x:arg => lemma47SplitLeviPair x
local notation:max "q" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "E" => S.map (plateauTrivialLineAxis e)
local notation "c" => trivialLineMovingGrading E

variable (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))

section Constancy

local notation:max "T₀" t:arg v:arg => prescribedIntermediateLocalStandard e d hd he S s href Z false t v
local notation:max "T₁" t:arg v:arg => prescribedIntermediateLocalStandard e d hd he S s href Z true t v
local notation:max "S₀" t:arg v:arg => prescribedComplementaryStandardModule e d hd he S s href Z t v (prescribedIntermediateSide e d S false)
local notation:max "S₁" t:arg v:arg => prescribedComplementaryStandardModule e d hd he S s href Z t v (prescribedIntermediateSide e d S true)
local notation:max "R₀" t:arg v:arg => prescribedIntermediateRestriction e d hd he S s href Z false t v
local notation:max "R₁" t:arg v:arg => prescribedIntermediateRestriction e d hd he S s href Z true t v
local notation:max "F₀" t:arg v:arg => prescribedIntermediateLocalShift e d hd he S s href Z false t v
local notation:max "F₁" t:arg v:arg => prescribedIntermediateLocalShift e d hd he S s href Z true t v
local notation:max "E₀" t:arg v:arg => prescribedIntermediateAmbientShift e d hd he S s href Z false t v
local notation:max "E₁" t:arg v:arg => prescribedIntermediateAmbientShift e d hd he S s href Z true t v
local notation:max "evA" t:arg v:arg =>
  prescribedIntermediateAmbientEvaluation e d hd he S s href Z true t v
local notation:max "evL" t:arg v:arg =>
  prescribedIntermediateLocalEvaluation e d hd he S s href Z true t v
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)

local notation:max "restricts" t:arg z:arg A:arg M:arg =>
  RestrictsToOperator (S₀ t z) (S₁ t z) (T₀ t z) (T₁ t z)
    A M (R₀ t z).toLinearMap (R₁ t z).toLinearMap
local notation:max "fixed" t:arg v:arg A:arg =>
  IntertwinesCompactShifts (S₀ t 0) (S₁ t 0) (S₀ t ((v).val : ℂ)) (S₁ t ((v).val : ℂ))
    (A zeroRay) (A v) (E₀ t ((v).val : ℂ)) (E₁ t ((v).val : ℂ))

set_option maxHeartbeats 1500000 in
/-- Knapp–Stein restriction to the moving Levi and naturality under
the common central determinant twist imply constancy of the actual
first operator on the fixed compact realizations. -/
theorem prescribedIntermediateFactor_constant (t : J → ℂ)
    (A : ∀ v : Ray, S₀ t ((v).val : ℂ) ⟶ S₁ t ((v).val : ℂ))
    (M : ∀ v : Ray, T₀ t ((v).val : ℂ) ⟶ T₁ t ((v).val : ℂ))
    (hKS : ∀ v : Ray, restricts t ((v).val : ℂ) (A v) (M v))
    (hcentral : ∀ v : Ray, IntertwinesCompactShifts
      (T₀ t 0) (T₁ t 0) (T₀ t ((v).val : ℂ)) (T₁ t ((v).val : ℂ))
      (M zeroRay) (M v) (F₀ t ((v).val : ℂ)) (F₁ t ((v).val : ℂ))) :
    ∀ v : Ray, fixed t v A := by
  intro v
  let z : ℂ := ((v).val : ℂ)
  exact intertwinesCompactShifts_of_restriction
    (S₀ t 0) (S₁ t 0) (S₀ t z) (S₁ t z) (T₀ t 0) (T₁ t 0) (T₀ t z) (T₁ t z)
    (A zeroRay) (A v) (M zeroRay) (M v)
    (R₀ t 0).toLinearMap (R₁ t 0).toLinearMap (R₀ t z).toLinearMap (R₁ t z).toLinearMap
    (E₀ t z) (E₁ t z) (F₀ t z) (F₁ t z)
    (evA t 0) (evA t z) (evL t 0) (evL t z)
    (prescribedIntermediateRestriction_evaluation e d hd he S s href Z true t 0)
    (prescribedIntermediateRestriction_evaluation e d hd he S s href Z true t z)
    (prescribedIntermediateAmbientShift_evaluation e d hd he S s href Z true t z)
    (prescribedIntermediateLocalShift_evaluation e d hd he S s href Z true t z)
    (prescribedIntermediateAmbientEvaluation_separates e d hd he S s href Z true t z)
    (prescribedIntermediateSourceShift_restriction e d hd he S s href Z t z)
    (hKS zeroRay) (hKS v) (hcentral v)

set_option maxHeartbeats 1500000 in
set_option cleanup.letToHave false in
/-- The compact constancy follows from the restriction identity with
one normalized operator on the moving Levi at the initial parameter. -/
theorem prescribedIntermediateFactor_constant_of_initial_operator (t : J → ℂ)
    (A : ∀ v : Ray, S₀ t ((v).val : ℂ) ⟶ S₁ t ((v).val : ℂ))
    (M : T₀ t 0 ⟶ T₁ t 0)
    (hKS : ∀ v : Ray, restricts t ((v).val : ℂ) (A v)
      (prescribedIntermediateTwistedOperator e d hd he S s href Z t M ((v).val : ℂ))) :
    ∀ v : Ray, fixed t v A := by
  let M' (v : Ray) := prescribedIntermediateTwistedOperator e d hd he S s href Z t M ((v).val : ℂ)
  have hzero (side : Bool) (u : (prescribedIntermediateLocalStandard e d hd he S s href Z side t 0).V) :
      prescribedIntermediateLocalShift e d hd he S s href Z side t 0 u = u := by
    let L₀ := prescribedIntermediateLocalStandard e d hd he S s href Z side t 0
    exact compactEquiv_apply_eq_self_of_evaluation L₀
      (prescribedIntermediateLocalEvaluation e d hd he S s href Z side t 0)
      (prescribedIntermediateLocalEvaluation_separates e d hd he S s href Z side t 0)
      (prescribedIntermediateLocalShift e d hd he S s href Z side t 0)
      (prescribedIntermediateLocalShift_evaluation e d hd he S s href Z side t 0) u
  have hm (u : (T₀ t 0).V) : Representations.linearMap (M' zeroRay) u = Representations.linearMap M u := by
    change Representations.linearMap (prescribedIntermediateTwistedOperator e d hd he S s href Z t M 0) u =
      Representations.linearMap M u
    have h := prescribedIntermediateTwistedOperator_apply_shift e d hd he S s href Z t M 0 u
    exact (congrArg (Representations.linearMap (prescribedIntermediateTwistedOperator e d hd he S s href Z t M 0))
      (hzero false u).symm).trans (h.trans (hzero true (Representations.linearMap M u)))
  refine prescribedIntermediateFactor_constant e d hd he S s href Z t A M' hKS ?_
  intro v u
  exact (prescribedIntermediateTwistedOperator_apply_shift e d hd he S s href Z t M ((v).val : ℂ) u).trans
    (congrArg (F₁ t ((v).val : ℂ)) (hm u).symm)

end Constancy

end ClassicalFPP.SectionFour

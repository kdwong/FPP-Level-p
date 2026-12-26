import ClassicalFPP.SectionFiveQuaternionicOrdinaryFullSplitAction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryDensityCoordinates
import ClassicalFPP.SectionFiveQuaternionicOrdinaryLeviCartan
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientInduction
import ClassicalFPP.OrdinaryInductionEvaluation

/-! The original ordinary half-density and evaluated action on split directions.

The full-Cartan half-density formula and the existing Cartan projection
are specialized to the prescribed original split family. Draft awaiting
its first examination.
-/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "Φ" =>
  (quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _)).trans
    (quaternionicOrdinaryCanonicalLieEquiv s m)
local notation "T" t => quaternionicOrdinaryFullCartanParameter s m
  (quaternionicOrdinaryCanonicalSplitWeights s m t)
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "χ" lam:max x:max => quaternionicResidualOrdinaryStandardParameters s m lam x

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ g := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- The existing full-Cartan parameter is the original real split
direction in the same ambient algebra. -/
theorem quaternionicOrdinarySplitCartanParameter_val (t : Fin s → ℝ) :
    (T t).val = (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m t := by
  apply (Φ).injective
  apply Subtype.ext
  have hc := quaternionicOrdinaryCartanParameter_matrix s m
    (quaternionicOrdinaryCanonicalSplitWeights s m t)
  have he := quaternionicResidualOrdinarySplitLeviElement_coordinates s m t
  have hv := congrArg Subtype.val (quaternionicOrdinaryLeviCanonicalEquiv_val s m
    (quaternionicResidualOrdinarySplitLeviElement s m t))
  exact hc.trans (he.symm.trans hv)

/-- The prescribed original split direction as an element of the actual
normalized ordinary parabolic. -/
def quaternionicResidualOrdinarySplitParabolicElement (t : Fin s → ℝ) :
    (N).parabolicData.parabolic := quaternionicOrdinaryCartanLift s m (T t)

theorem quaternionicResidualOrdinarySplitParabolicElement_val (t : Fin s → ℝ) :
    (quaternionicResidualOrdinarySplitParabolicElement s m t).val =
      (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m t :=
  quaternionicOrdinarySplitCartanParameter_val s m t

/-- The existing original Cartan projection identifies this parabolic
element with the already constructed element of the original Levi. -/
theorem quaternionicResidualOrdinarySplitParabolicElement_projection (t : Fin s → ℝ) :
    (N).parabolicData.projection (quaternionicResidualOrdinarySplitParabolicElement s m t) =
      quaternionicResidualOrdinarySplitLeviElement s m t := by
  change (N).parabolicData.projection (quaternionicOrdinaryCartanLift s m (T t)) = _
  rw [quaternionicOrdinaryProjection_cartan]
  apply Subtype.ext
  exact quaternionicOrdinarySplitCartanParameter_val s m t

/-- The actual ordinary half-density on every original split direction,
by the previously proved full-Cartan formula. -/
theorem quaternionicResidualOrdinaryHalfDensity_arbitrary_split (t : Fin s → ℝ) :
    (N).halfDensity.differential (quaternionicResidualOrdinarySplitParabolicElement s m t) =
      ∑ i : Fin s, (4 * (i.val : ℂ) + 2 * (m : ℂ) + 3) * (t i : ℂ) := by
  change quaternionicOrdinaryHalfDensityWeight s m (T t) = _
  rw [quaternionicOrdinaryHalfDensityWeight_apply, quaternionicOrdinaryCartanCoordinates_parameter]
  simp only [quaternionicOrdinaryCanonicalSplitWeights, Sum.elim_inr,
    Sum.elim_inl]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The original standard character on a split direction retains its
specified homogeneous-degree compensation. -/
theorem quaternionicResidualOrdinaryStandardParameters_arbitrary_split
    (lam : Weight s) (x t : Fin s → ℝ) :
    (χ lam x).differential (quaternionicResidualOrdinarySplitParabolicElement s m t) =
      ∑ i, ((x i : ℂ) - (lam i : ℂ) / 2) * (2 * (t i : ℂ)) := by
  have he := congrArg
    (fun a : PairCharacter (N).parabolicData.parabolicPair ↦
      a.differential (quaternionicResidualOrdinarySplitParabolicElement s m t))
    (quaternionicResidualOrdinaryStandardParameters_eq_levi_pullback s m lam x)
  change (χ lam x).differential (quaternionicResidualOrdinarySplitParabolicElement s m t) =
    (quaternionicResidualOrdinaryLeviParameters s m lam x).differential
      ((N).parabolicData.projection (quaternionicResidualOrdinarySplitParabolicElement s m t)) at he
  exact he.trans ((congrArg
    (fun Y : L ↦ (quaternionicResidualOrdinaryLeviParameters s m lam x).differential Y)
    (quaternionicResidualOrdinarySplitParabolicElement_projection s m t)).trans
      (quaternionicResidualOrdinaryLeviParameters_arbitrary_split s m lam x t))

/-- The complete inducing-fibre action, including the actual ordinary
half-density, on every original split direction. -/
theorem quaternionicResidualOrdinarySplitFibre_action
    (lam : Weight s) (x t : Fin s → ℝ) (z : (Z lam).V) :
    (Z lam).action
        ((N).parabolicData.projection (quaternionicResidualOrdinarySplitParabolicElement s m t)) z +
      ((N).halfDensity.differential (quaternionicResidualOrdinarySplitParabolicElement s m t) +
        (χ lam x).differential (quaternionicResidualOrdinarySplitParabolicElement s m t)) • z =
      (∑ i : Fin s, (2 * (x i : ℂ) + 4 * (i.val : ℂ) + 2 * (m : ℂ) + 3) * (t i : ℂ)) • z := by
  let a : ℂ := ∑ i, (lam i : ℂ) * (t i : ℂ)
  let b : ℂ := ∑ i : Fin s, (4 * (i.val : ℂ) + 2 * (m : ℂ) + 3) * (t i : ℂ)
  let c : ℂ := ∑ i, ((x i : ℂ) - (lam i : ℂ) / 2) * (2 * (t i : ℂ))
  have ha : (Z lam).action
      ((N).parabolicData.projection (quaternionicResidualOrdinarySplitParabolicElement s m t)) z =
      a • z :=
    (congrArg (fun Y : L ↦ (Z lam).action Y z)
      (quaternionicResidualOrdinarySplitParabolicElement_projection s m t)).trans
        (quaternionicResidualOrdinarySymmetricCoefficient_arbitrary_split_action s m lam t z)
  have hb : (N).halfDensity.differential (quaternionicResidualOrdinarySplitParabolicElement s m t) +
      (χ lam x).differential (quaternionicResidualOrdinarySplitParabolicElement s m t) = b + c :=
    congrArg₂ (fun u w : ℂ ↦ u + w)
      (quaternionicResidualOrdinaryHalfDensity_arbitrary_split s m t)
      (quaternionicResidualOrdinaryStandardParameters_arbitrary_split s m lam x t)
  have hs : a + (b + c) =
      ∑ i : Fin s, (2 * (x i : ℂ) + 4 * (i.val : ℂ) + 2 * (m : ℂ) + 3) * (t i : ℂ) := by
    dsimp only [a, b, c]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact (congrArg₂ (fun u w : (Z lam).V ↦ u + w) ha
    (congrArg (fun scalar : ℂ ↦ scalar • z) hb)).trans
      ((add_smul a (b + c) z).symm.trans (congrArg (fun scalar : ℂ ↦ scalar • z) hs))

/-- Evaluation of the actual normalized induced action has the computed
split scalar, by the established ordinary-induction evaluation theorem. -/
theorem quaternionicResidualOrdinaryStandardEvaluation_split
    (lam : Weight s) (x t : Fin s → ℝ)
    (w : (((N).parameterFunctor (χ lam x) (P).preservesBracket).obj (Z lam)).V) :
    (N).parameterEvaluation (P).preservesBracket (χ lam x) (Z lam)
        (((((N).parameterFunctor (χ lam x) (P).preservesBracket).obj (Z lam)).action)
          ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m t) w) =
      (∑ i : Fin s, (2 * (x i : ℂ) + 4 * (i.val : ℂ) + 2 * (m : ℂ) + 3) * (t i : ℂ)) •
        (N).parameterEvaluation (P).preservesBracket (χ lam x) (Z lam) w := by
  have he := (N).parameterEvaluation_action (P).preservesBracket (χ lam x) (Z lam)
    (quaternionicResidualOrdinarySplitParabolicElement s m t) w
  let S := ((N).parameterFunctor (χ lam x) (P).preservesBracket).obj (Z lam)
  have hv := congrArg (fun Y : g ↦
    (N).parameterEvaluation (P).preservesBracket (χ lam x) (Z lam) (S.action Y w))
      (quaternionicResidualOrdinarySplitParabolicElement_val s m t)
  exact hv.symm.trans (he.trans (quaternionicResidualOrdinarySplitFibre_action s m lam x t _))

/-- The half-density contribution in the reversed two-line exchange
is four, independently of the residual quaternionic rank. -/
theorem quaternionicResidualOrdinaryHalfDensity_exchange :
    (quaternionicResidualOrdinaryNormalizedData 2 m (quaternionicResidualRegularParameters 2)).halfDensity.differential
      (quaternionicResidualOrdinarySplitParabolicElement 2 m ![-1, 1]) = 4 := by
  rw [quaternionicResidualOrdinaryHalfDensity_arbitrary_split]
  norm_num [Fin.sum_univ_two] <;> ring

end ClassicalFPP.SectionFive

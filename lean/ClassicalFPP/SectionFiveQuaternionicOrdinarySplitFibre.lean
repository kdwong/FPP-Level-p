import ClassicalFPP.SectionFiveQuaternionicOrdinarySplitDensity

/-! Normalized fibre action on adjacent split lines and the first end. -/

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
  quaternionicResidualOrdinarySymmetricCoefficient TauCeti.GeneralLinear.coordinateHopfAlgebra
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
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

private theorem splitWeighted_single {s : ℕ} (c : Fin s → ℂ) (i : Fin s) :
    (∑ k, c k * (((Pi.single i (1 : ℝ) : Fin s → ℝ) k : ℝ) : ℂ)) = c i := by
  simp [Pi.single_apply, apply_ite, mul_ite]

set_option maxHeartbeats 400000 in
/-- Every adjacent exchange in the original ascending split flag has
the same normalized split scalar, independently of all other lines and
the residual quaternionic rank. -/
theorem quaternionicResidualOrdinaryNormalizedFibre_adjacent_split
    (lam : Weight s) (x : Fin s → ℝ) (i j : Fin s) (hij : j.val = i.val + 1)
    (z : (Z lam).V) :
    (pairCharacterTwist (χ lam x) ((N).inflationFunctor.obj (Z lam))).action
        (quaternionicResidualOrdinarySplitParabolicElement s m
          (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ))) z =
      (2 * ((x j : ℂ) - (x i : ℂ) + 2)) • z := by
  have hs : (∑ k : Fin s, (2 * (x k : ℂ) + 4 * (k.val : ℂ) + 2 * (m : ℂ) + 3) *
      ((((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) :
      Fin s → ℝ) k : ℝ) : ℂ)) =
      2 * ((x j : ℂ) - (x i : ℂ) + 2) := by
    simp only [Pi.sub_apply, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
    rw [splitWeighted_single, splitWeighted_single]
    have hj : (j.val : ℂ) = (i.val : ℂ) + 1 := by exact_mod_cast hij
    rw [hj]
    ring
  have hsplit := quaternionicResidualOrdinarySplitFibre_action s m lam x
    (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) z
  conv_rhs at hsplit => arg 1; rw [hs]
  let Y := quaternionicResidualOrdinarySplitParabolicElement s m
    (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ))
  let M := (Representations.restrictLieFunctor (N).parabolicData.projection
    (N).parabolicData.projection_inclusion (N).parabolicData.projection_adjoint).obj (Z lam)
  have hi : ((N).inflationFunctor.obj (Z lam)).action Y z =
      (Z lam).action ((N).parabolicData.projection Y) z +
        (N).halfDensity.differential Y • z :=
    pairCharacterTwist_action (N).halfDensity M Y z
  refine (pairCharacterTwist_action (χ lam x) ((N).inflationFunctor.obj (Z lam)) Y z).trans ?_
  refine (congrArg (fun v : (Z lam).V ↦ v + (χ lam x).differential Y • z) hi).trans ?_
  simpa only [Y, add_smul, add_assoc] using hsplit

/-- The first line of the original ascending split flag has the
original rank-one normalized scalar even
when the other quaternionic inducing lines are present. -/
theorem quaternionicResidualOrdinaryNormalizedFibre_first_end
    (hs : 0 < s) (lam : Weight s) (x : Fin s → ℝ) (z : (Z lam).V) :
    (pairCharacterTwist (χ lam x) ((N).inflationFunctor.obj (Z lam))).action
        (quaternionicResidualOrdinarySplitParabolicElement s m
          (Pi.single (⟨0, hs⟩ : Fin s) (1 : ℝ))) z =
      (2 * (x ⟨0, hs⟩ : ℂ) + 2 * (m : ℂ) + 3) • z := by
  have ht : (∑ k, (2 * (x k : ℂ) + 4 * (k.val : ℂ) + 2 * (m : ℂ) + 3) *
      ((((Pi.single (⟨0, hs⟩ : Fin s) (1 : ℝ)) : Fin s → ℝ) k : ℝ) : ℂ)) =
      2 * (x ⟨0, hs⟩ : ℂ) + 2 * (m : ℂ) + 3 := by
    simpa only [Nat.cast_zero, mul_zero, add_zero] using splitWeighted_single
      (fun k : Fin s ↦ 2 * (x k : ℂ) + 4 * (k.val : ℂ) + 2 * (m : ℂ) + 3)
      (⟨0, hs⟩ : Fin s)
  let Y := quaternionicResidualOrdinarySplitParabolicElement s m
    (Pi.single (⟨0, hs⟩ : Fin s) (1 : ℝ))
  let M := (Representations.restrictLieFunctor (N).parabolicData.projection
    (N).parabolicData.projection_inclusion (N).parabolicData.projection_adjoint).obj (Z lam)
  have hi : ((N).inflationFunctor.obj (Z lam)).action Y z =
      (Z lam).action ((N).parabolicData.projection Y) z +
        (N).halfDensity.differential Y • z :=
    pairCharacterTwist_action (N).halfDensity M Y z
  refine (pairCharacterTwist_action (χ lam x) ((N).inflationFunctor.obj (Z lam)) Y z).trans ?_
  refine (congrArg (fun v : (Z lam).V ↦ v + (χ lam x).differential Y • z) hi).trans ?_
  simpa only [Y, add_smul, add_assoc] using
    ((quaternionicResidualOrdinarySplitFibre_action s m lam x
      (Pi.single (⟨0, hs⟩ : Fin s) (1 : ℝ)) z).trans
        (congrArg (fun scalar : ℂ ↦ scalar • z) ht))

end ClassicalFPP.SectionFive

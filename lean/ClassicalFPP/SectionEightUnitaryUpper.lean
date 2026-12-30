import ClassicalFPP.SectionEightUnitaryRestriction

/-! Positive compact directions are strictly upper triangular on both rows of a component. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "t₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "b₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a
local notation "z₁" => (fun i ↦ (Sites.unitaryGrade S i : ℂ))
local notation "m₁" => (p₀ + q₀)
local notation "Π₁" => Sites.componentSupport S a
local notation "D₀" => diagonalEntries (z₁)
local notation "L₀" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "j₀" => Sites.componentAxis S a
local notation "L₂" => CompactFactor.block (StarCoordinates.phi C) (Π₁)ᶜ ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "inc" => Q.leviPair.inclusion

namespace StarCoordinates

theorem compact_positive_entry (X : P.k)
    (hX : X ∈ positiveRootSubalgebra D.h D.positiveElement)
    (i j : J) (hij : (C.weights i D.positiveElement).re ≤ (C.weights j D.positiveElement).re) :
    (C.phi X.val).val i j = 0 := by
  let f : P.k →ₗ[ℂ] Matrix (J) (J) ℂ :=
    (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))).incl.toLinearMap.comp
      C.compact.toLinearMap
  let g₀ := (Matrix.entryLinearMap ℂ ℂ i j).comp f
  have h : (positiveRootSubalgebra D.h D.positiveElement).toSubmodule ≤ g₀.ker := by
    simp only [positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ ↦ iSup_le fun hχ Y hY ↦ ?_
    change f Y i j = 0
    by_contra hn
    have he := matrix_genWeight_entry f C.weights
      (fun T x k l ↦ pairedCartan_bracket_entry D.h (opp) C.compact C.weights
        C.compact_diagonal T x k l) χ Y hY i j hn D.positiveElement
    rw [he,Complex.sub_re] at hχ
    exact (not_lt_of_ge hij) (sub_pos.mp hχ)
  exact h hX

theorem unitary_upper (X : L₀) (Y : L₂) (Z : P.k) (he : X.val + Y.val = Z.val)
    (hz : Z ∈ positiveRootSubalgebra D.h D.positiveElement) :
    (∀ i j : Fin p₀, ¬ i < j →
      C.unitaryLie V S hg a ha X (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = 0) ∧
    (∀ i j : Fin q₀, ¬ i < j →
      C.unitaryLie V S hg a ha X (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j)) = 0) := by
  constructor
  · intro i j h
    rw [C.unitary_restrict V S hg a ha X Y _ he,S.componentAxis_top,S.componentAxis_top]
    apply C.compact_positive_entry Z hz
    simp only [C.weights_apply,diagonalEntries,Sum.elim_inl]
    exact C.order.antitone ((t₀).monotone (le_of_not_gt h))
  intro i j h
  rw [C.unitary_restrict V S hg a ha X Y _ he,S.componentAxis_bottom,S.componentAxis_bottom]
  apply C.compact_positive_entry Z hz
  rw [C.weights_apply,C.weights_apply]
  change (-C.coords D.positiveElement ((b₀) i)).re ≤ (-C.coords D.positiveElement ((b₀) j)).re
  rw [Complex.neg_re,Complex.neg_re,neg_le_neg_iff]
  exact C.order.antitone ((contentLevelIndex S.unitaryGrade (-a)).monotone
    (Fin.rev_le_rev.mpr (le_of_not_gt h)))

end StarCoordinates

end ClassicalFPP.SectionEight

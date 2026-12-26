import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLevi
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRegularCoordinates
import ClassicalFPP.MatrixDiagonalCentralizerSupport

/-! The original ordinary Levi lies in the Levi obtained by merging the moving lines. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {s : ℕ}

/-- The split element taking value one on the moving lines and zero
on the fixed lines and residual factor defines the larger ordinary Levi. -/
def quaternionicMovingLineParameters (I : Finset (Fin s)) (i : Fin s) : ℝ :=
  if i ∈ I then 1 else 0

private def movingEigenvalue (I : Finset (Fin s)) (x : ℝ) : ℝ :=
  if ∃ i ∈ I, x = quaternionicResidualRegularParameters s i then 1
  else if ∃ i ∈ I, x = -quaternionicResidualRegularParameters s i then -1 else 0

private theorem regular_injective : Function.Injective (quaternionicResidualRegularParameters s) := by
  intro i j h
  exact quaternionicResidualRegularParameters_square_injective s (congrArg (fun x : ℝ ↦ x ^ 2) h)

private theorem movingEigenvalue_zero (I : Finset (Fin s)) : movingEigenvalue I 0 = 0 := by
  have hp : ¬∃ i ∈ I, (0 : ℝ) = quaternionicResidualRegularParameters s i := by
    rintro ⟨i, _, hi⟩
    linarith [quaternionicResidualRegularParameters_positive s i]
  have hn : ¬∃ i ∈ I, (0 : ℝ) = -quaternionicResidualRegularParameters s i := by
    rintro ⟨i, _, hi⟩
    linarith [quaternionicResidualRegularParameters_positive s i]
  simp only [movingEigenvalue, if_neg hp, if_neg hn]

private theorem movingEigenvalue_positive (I : Finset (Fin s)) (i : Fin s) :
    movingEigenvalue I (quaternionicResidualRegularParameters s i) =
      quaternionicMovingLineParameters I i := by
  have hp : (∃ j ∈ I, quaternionicResidualRegularParameters s i =
      quaternionicResidualRegularParameters s j) ↔ i ∈ I := by
    constructor
    · rintro ⟨j, hj, he⟩
      exact regular_injective he ▸ hj
    · exact fun hi ↦ ⟨i, hi, rfl⟩
  have hn : ¬∃ j ∈ I, quaternionicResidualRegularParameters s i =
      -quaternionicResidualRegularParameters s j := by
    rintro ⟨j, _, he⟩
    linarith [quaternionicResidualRegularParameters_positive s i,
      quaternionicResidualRegularParameters_positive s j]
  simp only [movingEigenvalue, hp, if_neg hn, quaternionicMovingLineParameters]

private theorem movingEigenvalue_negative (I : Finset (Fin s)) (i : Fin s) :
    movingEigenvalue I (-quaternionicResidualRegularParameters s i) =
      -quaternionicMovingLineParameters I i := by
  have hp : ¬∃ j ∈ I, -quaternionicResidualRegularParameters s i =
      quaternionicResidualRegularParameters s j := by
    rintro ⟨j, _, he⟩
    linarith [quaternionicResidualRegularParameters_positive s i,
      quaternionicResidualRegularParameters_positive s j]
  have hn : (∃ j ∈ I, -quaternionicResidualRegularParameters s i =
      -quaternionicResidualRegularParameters s j) ↔ i ∈ I := by
    constructor
    · rintro ⟨j, hj, he⟩
      exact regular_injective (neg_injective he) ▸ hj
    · exact fun hi ↦ ⟨i, hi, rfl⟩
  simp only [movingEigenvalue, if_neg hp, hn, quaternionicMovingLineParameters]
  split_ifs <;> norm_num

private theorem moving_eigenvalues (m : ℕ) (I : Finset (Fin s))
    (u : (Fin m ⊕ (Fin s ⊕ Fin s)) ⊕ (Fin m ⊕ (Fin s ⊕ Fin s))) :
    movingEigenvalue I (quaternionicOrdinaryCanonicalSplitEigenvalues s m
      (quaternionicResidualRegularParameters s) u) =
    quaternionicOrdinaryCanonicalSplitEigenvalues s m (quaternionicMovingLineParameters I) u := by
  rcases u with (z | (i | i)) | (z | (i | i)) <;>
    simp only [quaternionicOrdinaryCanonicalSplitEigenvalues,
      quaternionicOrdinaryCanonicalSplitWeights, OrdinaryInduction.splitDiagonalWeights,
      Sum.elim_inl, Sum.elim_inr, Algebra.algebraMap_self, RingHom.id_apply,
      neg_zero, movingEigenvalue_zero,
      movingEigenvalue_positive, movingEigenvalue_negative]

/-- The actual larger Levi, containing one merged general linear moving
block and the fixed quaternionic residual block. -/
abbrev quaternionicMovingBlockLevi (m : ℕ) (I : Finset (Fin s)) :=
  quaternionicResidualOrdinaryLevi s m (quaternionicMovingLineParameters I)

/-- Containment of the original ordinary Levi follows from the same
diagonal-centralizer criterion used in Section 4. The prescribed common
frame is unchanged. -/
theorem quaternionicMovingBlockLevi_contains_original (m : ℕ) (I : Finset (Fin s)) :
    quaternionicResidualOrdinaryLevi s m (quaternionicResidualRegularParameters s) ≤
      quaternionicMovingBlockLevi m I := by
  let ε := signaturePlaneSign (Fin (s + m)) (Fin s)
  let Φ := (quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _)).trans
    (quaternionicOrdinaryCanonicalLieEquiv s m)
  let a := quaternionicOrdinaryCanonicalSplitEigenvalues s m (quaternionicResidualRegularParameters s)
  let b := quaternionicOrdinaryCanonicalSplitEigenvalues s m (quaternionicMovingLineParameters I)
  intro X hX
  let Y := (Φ X).val
  have ha : Commute Y (Matrix.diagonal (fun i ↦ (a i : ℂ))) :=
    quaternionicResidualOrdinaryLeviCanonicalEquiv_commutes s m
      (quaternionicResidualRegularParameters s) ⟨X, hX⟩
  have hb : Commute Y (Matrix.diagonal (fun i ↦ (b i : ℂ))) := by
    apply (SectionFour.commute_realDiagonal_iff_support b Y).mpr
    intro i j hij
    apply (SectionFour.commute_realDiagonal_iff_support a Y).mp ha i j
    intro he
    apply hij
    exact (moving_eigenvalues m I i).symm.trans
      ((congrArg (movingEigenvalue I) he).trans (moving_eigenvalues m I j))
  change ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
    (quaternionicMovingLineParameters I), X⁆ = 0
  apply Φ.injective
  change Φ ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
    (quaternionicMovingLineParameters I), X⁆ = Φ 0
  rw [Φ.map_lie, map_zero]
  apply Subtype.ext
  have hs : (Φ ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
      (quaternionicMovingLineParameters I))).val = Matrix.diagonal (fun i ↦ (b i : ℂ)) := by
    change (quaternionicOrdinaryCanonicalLieEquiv s m
      (quaternionicSymplecticComplexificationMap ε ((1 : ℂ) ⊗ₜ[ℝ]
        quaternionicResidualSplitElement s m (quaternionicMovingLineParameters I)))).val = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
    exact quaternionicOrdinaryCanonicalLieEquiv_split s m (quaternionicMovingLineParameters I)
  change (Φ _).val * Y - Y * (Φ _).val = 0
  rw [hs]
  exact sub_eq_zero.mpr hb.eq.symm

end ClassicalFPP.SectionFive

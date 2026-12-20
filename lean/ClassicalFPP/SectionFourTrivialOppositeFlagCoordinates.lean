import ClassicalFPP.SectionFourTrivialPrescribedStageModules
import ClassicalFPP.SectionFourOriginalCartanPoint
import ClassicalFPP.SectionFourOriginalCompactCartan
import ClassicalFPP.OrdinaryOppositeTransport

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (x : Fin n → ℝ)

local notation "G" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "P" => originalSymplecticCartanPair n
local notation "θ" => complexificationLieEquiv (P).theta
local notation "M" => symplecticComplexification (I := Fin n)
local notation:max "q" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "p" a:arg => lemma47OriginalSplitLeviProjection n a
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin n)
local notation:max "N" a:arg => lemma47SplitNormalizedData a

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ G := isKilling_complexification

private theorem splitWeights_neg (i : Fin n ⊕ Fin n) : w (-x) i = -(w x i) := by
  cases i <;> simp [OrdinaryInduction.splitDiagonalWeights]

theorem oppositeFlag_samePartition (i j : Fin n ⊕ Fin n) :
    w (-x) i = w (-x) j ↔ w x i = w x j := by
  rw [splitWeights_neg, splitWeights_neg, neg_inj]

private theorem theta_matrix (X : G) : (M (θ X)).val = -(M X).val.transpose :=
  symplecticComplexification_theta (P).theta (fun _ ↦ rfl) X

private theorem theta_maps_splitParabolic : (q (-x)).map (θ).toLieHom = q x := by
  ext X
  change (∃ Y ∈ q (-x), θ Y = X) ↔ X ∈ q x
  have hmap (a : Fin n → ℝ) (Y : G) (hY : Y ∈ q (-a)) : θ Y ∈ q a := by
    change (M Y).val.BlockTriangular (fun i ↦ -(w (-a) i)) at hY
    change (M (θ Y)).val.BlockTriangular (fun i ↦ -(w a i))
    intro i j hij
    have hlt : -(w (-a) i) < -(w (-a) j) := by
      rw [splitWeights_neg, splitWeights_neg, neg_neg, neg_neg]
      exact neg_lt_neg_iff.mp hij
    rw [theta_matrix, Matrix.neg_apply, Matrix.transpose_apply, hY (i := j) (j := i) hlt, neg_zero]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact hmap x Y hY
  · intro hX
    have hx : X ∈ q (-(-x)) := by simpa only [neg_neg] using hX
    refine ⟨θ X, hmap (-x) X hx, (M).injective (Subtype.ext ?_)⟩
    change (M (θ (θ X))).val = (M X).val
    rw [theta_matrix, theta_matrix, Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]

/-- The Cartan involution sends the original opposite flag to the
original flag. -/
def lemma47SplitOppositeParabolicEquiv : q (-x) ≃ₗ⁅ℂ⁆ q x :=
  (θ).ofSubalgebras (q (-x)) (q x) (theta_maps_splitParabolic x)

local notation "o" => lemma47SplitOppositeParabolicEquiv x

@[simp] theorem lemma47SplitOppositeParabolicEquiv_val (Y : q (-x)) :
    (o Y).val = θ Y.val := rfl

/-- Block diagonal projection commutes with the Cartan involution. -/
theorem lemma47SplitOpposite_projection (Y : q (-x)) :
    (p x (o Y)).val = θ (p (-x) Y).val := by
  apply (M).injective
  apply Subtype.ext
  change (M (p x (o Y)).val).val = (M (θ (p (-x) Y).val)).val
  rw [theta_matrix]
  ext i j
  rw [lemma47OriginalSplitLeviProjection_entry, Matrix.neg_apply, Matrix.transpose_apply,
    lemma47OriginalSplitLeviProjection_entry]
  by_cases h : w x i = w x j
  · have h' := (oppositeFlag_samePartition x j i).mpr h.symm
    rw [if_pos h, if_pos h', lemma47SplitOppositeParabolicEquiv_val, theta_matrix,
      Matrix.neg_apply, Matrix.transpose_apply]
  · have h' : w (-x) j ≠ w (-x) i := fun e ↦ h ((oppositeFlag_samePartition x j i).mp e).symm
    rw [if_neg h, if_neg h', neg_zero]

/-- The half-density is invariant under this conjugation because the
two adjoint actions on the nilpotent radicals are similar. -/
theorem lemma47SplitOpposite_halfDensity (Y : q (-x)) :
    (N x).halfDensity.differential (o Y) = (N (-x)).halfDensity.differential Y := by
  refine (N x).halfDensity_eq_of_conjugate_kernel (N (-x)) θ o
    (fun T ↦ (lemma47SplitOppositeParabolicEquiv_val x T).symm) ?_ Y
  intro T
  change p x (o T) = 0 ↔ p (-x) T = 0
  have hproj := lemma47SplitOpposite_projection x T
  have hzero : θ (0 : G) = 0 := map_zero θ
  constructor
  · intro h
    apply Subtype.ext
    change (p (-x) T).val = 0
    apply (θ).injective
    exact hproj.symm.trans ((congrArg Subtype.val h).trans hzero.symm)
  · intro h
    apply Subtype.ext
    change (p x (o T)).val = 0
    exact hproj.trans ((congrArg θ (congrArg Subtype.val h)).trans hzero)

section Parameters

variable {m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b

/-- With determinant parameters expressed on the fixed original axes,
Cartan conjugation reverses the parameter on the original flag. -/
theorem lemma47SplitOpposite_parameter
    (e : Fin m ⊕ Sigma I ≃ Fin n) (d : J → ℝ) (t : J → ℂ)
    (Y : q (-(lemma47SplitAxis I e d))) :
    let x := lemma47SplitAxis I e d
    (lemma47SplitDeterminantParameters x d (-t)).differential
        (lemma47SplitOppositeParabolicEquiv x Y) =
      (lemma47AssociatedDeterminantParameters e (-x) t).differential Y := by
  intro x
  rw [lemma47AssociatedDeterminantParameters_differential e d (-x) t Y
    (oppositeFlag_samePartition x), lemma47SplitDeterminantParameters_differential]
  simp only [lemma47SplitProjectedFibreTrace_eq_sum, Pi.neg_apply,
    lemma47SplitOppositeParabolicEquiv_val, theta_matrix, Matrix.neg_apply, Matrix.transpose_apply,
    Finset.sum_neg_distrib, neg_mul_neg] <;> rfl

end Parameters

end ClassicalFPP.SectionFour

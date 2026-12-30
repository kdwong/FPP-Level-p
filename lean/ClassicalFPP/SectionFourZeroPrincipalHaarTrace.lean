import ClassicalFPP.SectionFourZeroPrincipalData
import ClassicalFPP.SectionFourTrivialModularTrace
import ClassicalFPP.OrdinaryInductionMixedPairing

/-! The mixed trace identity for the line-only principal series. -/

noncomputable section

open LieAlgebra Matrix Langlands.RealCoveringGroups
open scoped ComplexConjugate TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- A regular grading for the original minimal split parabolic. -/
def zeroPrincipalSplitGrading (i : Fin n) : ℝ := (n : ℝ) - i.val

local notation "p₀" => lemma47SplitParabolicMatrixLie (S := ℝ) (zeroPrincipalSplitGrading n)
local notation "p" => zeroSplitParabolic n
local notation "N" => originalZeroFinePrincipalData n

theorem zeroPrincipal_parabolic_eq_splitFlag :
    p = lemma47OriginalSplitParabolicLie n (zeroPrincipalSplitGrading n) := by
  ext X
  rw [zeroSplitParabolic_mem]
  change (∀ i j, zeroSplitDiagonal n i < zeroSplitDiagonal n j →
    (symplecticComplexification X).val i j = 0) ↔
      ∀ ⦃i j⦄, -OrdinaryInduction.splitDiagonalWeights (R := ℝ) (zeroPrincipalSplitGrading n) j <
        -OrdinaryInduction.splitDiagonalWeights (R := ℝ) (zeroPrincipalSplitGrading n) i →
        (symplecticComplexification X).val i j = 0
  have h (i : Fin n ⊕ Fin n) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (zeroPrincipalSplitGrading n) i =
        zeroSplitDiagonal n i := by
    cases i <;> simp [OrdinaryInduction.splitDiagonalWeights, zeroPrincipalSplitGrading, zeroSplitDiagonal]
  simp only [h, neg_lt_neg_iff]

/-- The real tangent included in the actual ordinary algebraic datum. -/
def zeroPrincipalRealParabolicTangent (Y : p₀) : p :=
  ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, (zeroPrincipal_parabolic_eq_splitFlag n).symm ▸
    (lemma47SplitRealParabolicTangent (zeroPrincipalSplitGrading n) Y).property⟩

private theorem zeroPrincipal_trace_ad (Y : p₀) :
    LinearMap.trace ℂ p (LieAlgebra.ad ℂ p (zeroPrincipalRealParabolicTangent n Y)) =
      (LinearMap.trace ℝ p₀ (LieAlgebra.ad ℝ p₀ Y) : ℂ) :=
  complexified_adjoint_trace p₀ p
    ((lemma47Split_real_parabolic_complexification (zeroPrincipalSplitGrading n)).trans
      (zeroPrincipal_parabolic_eq_splitFlag n).symm) Y (zeroPrincipalRealParabolicTangent n Y) rfl

private theorem zeroPrincipal_parameter_real_on_diagonal
    (ν : Module.Dual ℂ (Fin n → ℂ))
    (hν : ∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0)
    (d : Fin n → ℝ) : (ν (fun i ↦ (d i : ℂ))).im = 0 := by
  let z : Fin n → ℂ := fun i ↦ (d i : ℂ)
  have hz : z = ∑ i, (d i : ℂ) • (Pi.single i (1 : ℂ)) := by
    funext j
    simp [z, Pi.single_apply]
  change (ν z).im = 0
  rw [hz, map_sum, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hi : (ν (Pi.single i 1)).im = 0 := hν i
  simp only [hi, mul_zero, zero_mul, add_zero]

/-- In the minimal split parabolic the finite inducing Cartan has zero
Lie action. The two opposite real parameters therefore give precisely
the adjoint trace in the mixed invariance identity. -/
theorem zeroPrincipal_inducingDifferentials_mixed_trace
    (Z : Representations.{0} (zeroSignCartanPair n)) (ν : Module.Dual ℂ (Fin n → ℂ))
    (hν : ∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0)
    (Y : p₀) (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) :
    let X : (N).induction.parabolicData.parabolic := zeroPrincipalRealParabolicTangent n Y
    let D (weight : Module.Dual ℂ (Fin n → ℂ)) (v : Z.V) :=
      Z.action ((N).induction.parabolicData.projection X) v +
        ((N).induction.halfDensity.differential X + ((N).split.character weight).differential X) • v
    ∀ v w, b (D ν v) w + b v (D (-ν) w) =
      (LinearMap.trace ℝ p₀ (LieAlgebra.ad ℝ p₀ Y) : ℂ) * b v w := by
  intro X D
  have hskew (v w : Z.V) : b (Z.action ((N).induction.parabolicData.projection X) v) w +
      b v (Z.action ((N).induction.parabolicData.projection X) w) = 0 := by
    change b (Z.action 0 v) w + b v (Z.action 0 w) = 0
    rw [map_zero Z.action]
    simp only [LinearMap.zero_apply, map_zero, zero_add]
  have hr : (ν ((N).split.projection X)).im = 0 := by
    have hproj : (N).split.projection X = fun i ↦ (Y.val.val (.inl i) (.inl i) : ℂ) := by
      funext i
      change (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] Y.val)).val (.inl i) (.inl i) = _
      rw [symplecticComplexification_tmul, one_smul]
      rfl
    rw [hproj]
    exact zeroPrincipal_parameter_real_on_diagonal n ν hν _
  have hc : conj (ν ((N).split.projection X)) = ν ((N).split.projection X) := by
    exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im, hr, neg_zero])
  have htrace : LinearMap.trace ℂ (N).induction.parabolicData.radical.V
      ((N).induction.parabolicData.radical.action X) =
      (LinearMap.trace ℝ p₀ (LieAlgebra.ad ℝ p₀ Y) : ℂ) := zeroPrincipal_trace_ad n Y
  have hδ : conj ((N).induction.halfDensity.differential X) = (N).induction.halfDensity.differential X := by
    rw [(N).induction.halfTrace X, htrace, map_mul, Complex.conj_ofReal]
    congr 1
    norm_num [map_ofNat]
  intro v w
  rw [← htrace]
  exact (N).induction.inducingDifferentials_mixed_trace (N).split Z ν X b hskew hc hδ v w

end ClassicalFPP.SectionFour

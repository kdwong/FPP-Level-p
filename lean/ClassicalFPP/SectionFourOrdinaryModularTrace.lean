import AlgebraicFPP.Symplectic.OrdinaryMixedTrace
import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.OuterRadicalTrace
import ClassicalFPP.OrdinaryParabolicAdjointTrace
import ClassicalFPP.OrdinaryInductionMixedPairing
import ClassicalFPP.SectionFourOrdinaryFlagComparison
import ClassicalFPP.SectionFourCentralOrdinaryInductionGeometry
import ClassicalFPP.SectionFourCentralOrdinaryLieFibers
import ClassicalFPP.SectionFourMovingSign
import ClassicalFPP.BlockTriangularTrace

/-! The modular trace of the ordinary parabolic for the positive-plane datum. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η

private theorem matrixFamily_trace_ad
    {I : Type*} [Fintype I] {F : I → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (Y : ∀ i, Matrix (F i) (F i) ℂ) :
    LinearMap.trace ℂ _ (LieAlgebra.ad ℂ (∀ i, Matrix (F i) (F i) ℂ) Y) = 0 := by
  classical
  let M (i : I) := Matrix (F i) (F i) ℂ
  let D := LieAlgebra.ad ℂ (∀ i, M i) Y
  let ι (i : I) := LinearMap.single ℂ M i
  let π (i : I) := LinearMap.proj (R := ℂ) (φ := M) i
  have hid : (∑ i, (ι i).comp (π i)) = LinearMap.id := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
    exact LinearMap.sum_single_apply M y
  have hd (i : I) : (π i).comp (D.comp (ι i)) = LieAlgebra.ad ℂ (M i) (Y i) := by
    apply LinearMap.ext
    intro v
    change ⁅Y i, Pi.single i v i⁆ = ⁅Y i, v⁆
    rw [Pi.single_eq_same]
  calc
    _ = LinearMap.trace ℂ _ (D.comp (∑ i, (ι i).comp (π i))) := by
      rw [hid, LinearMap.comp_id]
    _ = ∑ i, LinearMap.trace ℂ (M i) ((π i).comp (D.comp (ι i))) := by
      have he : D.comp (∑ i, (ι i).comp (π i)) = ∑ i, (D.comp (ι i)).comp (π i) := by
        apply LinearMap.ext
        intro y
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      rw [he, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact LinearMap.trace_comp_comm' (π i) (D.comp (ι i))
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [hd]
      exact MatrixNormalization.trace_matrix_ad (Y i)

/-- The adjoint trace on the actual ordinary Levi vanishes, by its
decomposition into general linear Lie algebras. -/
theorem centralOrdinaryLevi_trace_ad (X : (G).levi) :
    LinearMap.trace ℂ (G).levi (LieAlgebra.ad ℂ (G).levi X) = 0 := by
  let E : centralOrdinaryFiberLieAlgebras s hs ≃ₗ⁅ℂ⁆ (G).levi :=
    centralOrdinaryLeviFiberLieEquiv s hs
  rw [← show E (E.symm X) = X from E.apply_symm_apply X,
    ← LieAlgebra.conj_ad_apply E, LinearMap.trace_conj']
  exact matrixFamily_trace_ad (E.symm X)

private local instance (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) :
    J.leviPair.Presentation := J.leviPresentation

/-- On the real tangent of the chosen ordinary parabolic the radical
trace equals the adjoint trace of the real parabolic. -/
theorem centralOrdinary_radical_trace_real
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (Y : J.outerRealParabolic) :
    let N := J.data.outer.parabolicData
    let X : N.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    LinearMap.trace ℂ N.radical.V (N.radical.action X) =
      (LinearMap.trace ℝ J.outerRealParabolic
        (LieAlgebra.ad ℝ J.outerRealParabolic Y) : ℂ) := by
  exact J.outerRadical_trace_ad_real (centralOrdinaryLevi_trace_ad hs hpos η hη hlen hform) Y

private theorem centralOrdinary_moving_parameter_real
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace)
    (hν : ∀ (H : (G).splitSpace) (H₀ : LieAlgebra.Symplectic.sp (Fin n) ℝ),
      H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (ν H).im = 0)
    (E : Finset (centralOrdinaryLineIndices (n := n) s)) (t : ℝ)
    (Y : J.outerRealParabolic) :
    let N := J.data.outer
    let S := J.data.outerSplit
    let X : N.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    let νt := ν + (t : ℂ) • centralMovingLineDirection hs hpos η hη hlen hform E
    conj (νt (S.projection X)) = νt (S.projection X) := by
  intro N S X νt
  obtain ⟨d, hd⟩ :=
    centralOrdinarySplitProjection_exists_realSplit hs hpos η hη hlen hform J Y.val
  have hX : (S.projection X).val.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d := by
    change (J.data.outerSplit.projection X).val.val = _
    rw [J.outer_split]
    exact hd
  have him₀ := hν (S.projection X) (centralRealSplitLinear s hs d) hX
  have himD : (centralMovingLineDirection hs hpos η hη hlen hform E (S.projection X)).im = 0 := by
    simp only [centralMovingLineDirection, LinearMap.sum_apply, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro i _
    change ((centralRealSplitCoordinates s hs (S.projection X).val.val).val
      (Sum.inl (centralSplitAxisRepresentative s i.val))
      (Sum.inl (centralSplitAxisRepresentative s i.val))).im = 0
    rw [hX, centralRealSplitCoordinates_split, Matrix.fromBlocks_apply₁₁,
      Matrix.diagonal_apply_eq, Complex.ofReal_im]
  have him : (νt (S.projection X)).im = 0 := by
    simp only [νt, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_im,
      Complex.mul_im, Complex.ofReal_im, him₀, himD, mul_zero, zero_mul, add_zero]
  apply Complex.ext
  · exact Complex.conj_re _
  · rw [Complex.conj_im, him, neg_zero]

/-- The normalized ordinary inducing differentials at opposite parameters
along the moving-line deformation satisfy the trace identity for the
invariant Haar pairing. -/
theorem centralOrdinary_inducingDifferentials_mixed_real_trace
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (Z : Representations.{0} J.leviPair) (ν : Module.Dual ℂ (G).splitSpace)
    (hν : ∀ (H : (G).splitSpace) (H₀ : LieAlgebra.Symplectic.sp (Fin n) ℝ),
      H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (ν H).im = 0)
    (E : Finset (centralOrdinaryLineIndices (n := n) s)) (t : ℝ)
    (Y : J.outerRealParabolic) (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) :
    let N := J.data.outer
    let S := J.data.outerSplit
    let X : N.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    let νt := ν + (t : ℂ) • centralMovingLineDirection hs hpos η hη hlen hform E
    let D (μ : Module.Dual ℂ (G).splitSpace) (v : Z.V) :=
      Z.action (N.parabolicData.projection X) v +
        (N.halfDensity.differential X + (S.character μ).differential X) • v
    (∀ v w, b (Z.action (N.parabolicData.projection X) v) w +
      b v (Z.action (N.parabolicData.projection X) w) = 0) →
    ∀ v w, b (D νt v) w + b v (D (-νt) w) =
      (LinearMap.trace ℝ J.outerRealParabolic
        (LieAlgebra.ad ℝ J.outerRealParabolic Y) : ℂ) * b v w := by
  intro N S X νt D hskew v w
  exact N.inducingDifferentials_of_real_trace S Z νt X b hskew
    (centralOrdinary_moving_parameter_real hs hpos η hη hlen hform J ν hν E t Y) _
    (centralOrdinary_radical_trace_real hs hpos η hη hlen hform J Y) v w

end ClassicalFPP.SectionFour

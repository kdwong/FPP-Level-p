import ClassicalFPP.SectionFourMovingBlockTwist
import ClassicalFPP.OrdinaryOuterRealParabolic

/-! The real flag underlying the ordinary parabolic of the central datum. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {r s j b : ℕ} (hs : 2 * s ≤ r) (hpos : 0 < s)
    (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
private local instance (n : ℕ) : Module.Finite ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  inferInstance

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "sp" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "Sp" => Matrix.symplecticGroup (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] sp
local notation "C" => centralRealCartanChange s hs

private theorem centralComplexSplitSpan_part_mem (q : ℂ →ₗ[ℝ] ℝ) (H : g)
    (hH : H ∈ centralComplexSplitSpan s hs) (z : ℂ) :
    complexificationPart q (z • H) ∈ LinearMap.range (centralRealSplitLinear s hs) := by
  induction hH using Submodule.span_induction generalizing z with
  | mem H hH =>
    obtain ⟨x, rfl⟩ := hH
    refine ⟨q z • x, ?_⟩
    rw [TensorProduct.smul_tmul', complexificationPart_tmul, map_smul, smul_eq_mul, mul_one]
  | zero => simp
  | add H J _ _ hH hJ =>
    rw [smul_add, map_add]
    exact add_mem (hH z) (hJ z)
  | smul c H _ hH =>
    rw [smul_smul]
    exact hH (z * c)

/-- The real noncompact grading of any chosen ordinary parabolic of
the central datum is a real split diagonal in the mixed Cartan frame. -/
theorem centralOrdinaryGrading_exists_realSplit
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) :
    ∃ x : centralSplitFunctions s hs,
      J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x := by
  obtain ⟨Y, hY⟩ := J.ordinaryGrading_real
  have hθ : complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin r))
      J.ordinaryGrading.val = -J.ordinaryGrading.val := by
    change complexificationLieEquiv (originalSymplecticCartanPair r).theta
      J.ordinaryGrading.val = _
    rw [← (G).theta_include, J.ordinaryGrading_noncompact]
    rfl
  have hS := centralCommonCartan_theta_neg_mem_splitSpan s hs J.ordinaryGrading hθ
  have h := centralComplexSplitSpan_part_mem hs Complex.reLm J.ordinaryGrading.val hS 1
  rw [one_smul, hY, complexificationPart_tmul,
    show Complex.reLm 1 = 1 from rfl, one_smul] at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hY.trans (congrArg (fun Z : sp ↦ (1 : ℂ) ⊗ₜ[ℝ] Z) hx.symm)⟩

/-- The Killing-orthogonal split projection of a real tangent lies in
the real split Cartan of the chosen datum. -/
theorem centralOrdinarySplitProjection_exists_realSplit
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (X : sp) :
    ∃ d : centralSplitFunctions s hs,
      (J.splitProjection ((1 : ℂ) ⊗ₜ[ℝ] X)).val.val =
        (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d := by
  let Z := J.splitProjection ((1 : ℂ) ⊗ₜ[ℝ] X)
  have hZ : (G).thetaCartan Z.val = -Z.val := by
    have h := Module.End.mem_eigenspace_iff.mp Z.property
    change (G).thetaCartan Z.val = (-1 : ℂ) • Z.val at h
    simpa only [neg_one_smul] using h
  have hθ := (G).theta_include Z.val
  rw [hZ] at hθ
  have hspan := centralCommonCartan_theta_neg_mem_splitSpan s hs Z.val (by
    exact hθ.symm)
  obtain ⟨d, hd⟩ := centralComplexSplitSpan_part_mem hs Complex.reLm Z.val.val hspan 1
  obtain ⟨e, he⟩ := centralComplexSplitSpan_part_mem hs Complex.imLm Z.val.val hspan 1
  rw [one_smul] at hd he
  let U := centralRealSplitLinear s hs d
  let V := centralRealSplitLinear s hs e
  have hdecomp : Z.val.val = (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V := by
    simpa only [← hd, ← he, U, V] using complexification_eq_parts Z.val.val
  let W := centralOriginalRealSplitElement s hs hpos η hη hlen hform e
  have hpair := J.splitProjection_orthogonal ((1 : ℂ) ⊗ₜ[ℝ] X) W
  change killingForm ℂ g ((1 : ℂ) ⊗ₜ[ℝ] X) ((1 : ℂ) ⊗ₜ[ℝ] V) =
    killingForm ℂ g Z.val.val ((1 : ℂ) ⊗ₜ[ℝ] V) at hpair
  have hK : killingForm ℂ g = (killingForm ℝ sp).baseChange ℂ :=
    LieModule.traceForm_baseChange ℝ sp sp ℂ
  rw [hdecomp, hK, map_add, LinearMap.add_apply] at hpair
  have hVV := congrArg Complex.im hpair
  simp only [LinearMap.BilinForm.baseChange_tmul, Complex.real_smul, mul_one, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    mul_zero, zero_add, add_zero] at hVV
  have hVθ : (originalSymplecticCartanPair r).theta V = -V := by
    apply Subtype.ext
    change -V.val.transpose = -V.val
    rw [centralRealSplitLinear_transpose]
  have hV : V = 0 := by
    by_contra hne
    have hp := (originalSymplecticCartanPair r).isCartan.2 V hne
    change 0 < -killingForm ℝ sp V ((originalSymplecticCartanPair r).theta V) at hp
    rw [hVθ, map_neg, neg_neg, ← hVV] at hp
    exact (lt_irrefl 0) hp
  exact ⟨d, by rw [hdecomp, hV, TensorProduct.tmul_zero, add_zero]⟩

/-- The ordinary complex parabolic is the flag subalgebra of the
real split diagonal that represents its own grading. -/
theorem centralOrdinaryParabolic_eq_splitFlag
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (x : centralSplitFunctions s hs)
    (hJ : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x) :
    J.data.outer.parabolicData.parabolic =
      (lemma47SplitParabolicMatrixLie (S := ℂ) x.val).comap (centralRealSplitCoordinates s hs).toLieHom := by
  rw [J.outerParabolic_eq_nonnegativeAdjoint, hJ, centralSplitParabolic_eq_nonnegativeAdjoint hs x]

/-- An infinitesimal vector of the chosen ordinary real parabolic has
an exponential one-parameter subgroup in the corresponding real flag. -/
theorem centralOrdinaryParabolic_exists_flagExponential
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) :
    ∃ x : centralSplitFunctions s hs,
      J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x ∧
      ∀ X : J.outerRealParabolic,
        ∃ a : Multiplicative ℝ →* centralRealSplitFlagParabolic hs x.val,
          ∀ t : ℝ, (a (Multiplicative.ofAdd t)).val.val = NormedSpace.exp (t • X.val.val) := by
  obtain ⟨x, hx⟩ := centralOrdinaryGrading_exists_realSplit hs hpos η hη hlen hform J
  refine ⟨x, hx, fun X ↦ ?_⟩
  have hX := X.property
  change (1 : ℂ) ⊗ₜ[ℝ] X.val ∈ J.data.outer.parabolicData.parabolic at hX
  rw [centralOrdinaryParabolic_eq_splitFlag hs hpos η hη hlen hform J x hx] at hX
  exact exists_centralRealSplitFlagExponential hs x.val X.val
    ((centralSplitParabolic_realMatrix hs x.val X.val).mp hX)

/-- If the ordinary real flag is contained in the moving flag, the
restriction of the moving determinant character to the ordinary group
has the prescribed change of inducing differential on every real
ordinary infinitesimal vector. -/
theorem centralOrdinaryFlag_restrictedTwist_differential
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (E : Finset (centralOrdinaryLineIndices (n := r) s))
    (hcontains : centralRealSplitFlagParabolic hs x.val ≤ centralMovingLineParabolicGroup hs E)
    (ν : Module.Dual ℂ (G).splitSpace) (v : ℂ) (X : J.outerRealParabolic) :
    let Y : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] X.val, X.property⟩
    let ν' := ν + v • centralMovingLineDirection hs hpos η hη hlen hform E
    ∃ a : Multiplicative ℝ →* centralRealSplitFlagParabolic hs x.val,
      (∀ t : ℝ, (a (Multiplicative.ofAdd t)).val.val = NormedSpace.exp (t • X.val.val)) ∧
      HasDerivAt (fun t : ℝ ↦
        ((centralMovingTwist hs E v).comp (Subgroup.inclusion hcontains)
          (a (Multiplicative.ofAdd t)) : ℂ))
        ((J.data.outerSplit.character ν').differential Y -
          (J.data.outerSplit.character ν).differential Y) 0 := by
  dsimp only
  have hX := X.property
  change (1 : ℂ) ⊗ₜ[ℝ] X.val ∈ J.data.outer.parabolicData.parabolic at hX
  rw [centralOrdinaryParabolic_eq_splitFlag hs hpos η hη hlen hform J x hx] at hX
  obtain ⟨a, ha⟩ := exists_centralRealSplitFlagExponential hs x.val X.val
    ((centralSplitParabolic_realMatrix hs x.val X.val).mp hX)
  refine ⟨a, ha, ?_⟩
  exact centralMovingTwist_matches_ordinaryDifferential hs hpos η hη hlen hform
    J ν E v X.val X.property ((Subgroup.inclusion hcontains).comp a) ha

end ClassicalFPP.SectionFour


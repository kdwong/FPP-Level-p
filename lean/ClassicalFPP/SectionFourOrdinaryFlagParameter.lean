import ClassicalFPP.SectionFourOrdinaryFlagDifferential
import ClassicalFPP.ParabolicParameterCharacters

/-! The continuous inducing character of the prescribed real flag parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "C" => centralRealCartanChange s hs
local notation "I" => Fin (n - s)
local notation "Flag[" x "]" => centralRealSplitFlagParabolic hs (Subtype.val x)
local notation "E" => centralSplitFunctionEquiv s hs
local notation "L" => centralOriginalRealSplitLinear s hs hpos mu hmu hlen hform
local notation "dim[" q "]" => (Fintype.card {i : Fin n // centralSplitAxis s hs i = q} : ℝ)
local notation "log[" x "," q "]" =>
  centralFlagGradeLogAbsDet hs (Subtype.val x) (Subtype.val x (centralSplitAxisRepresentative s q))

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

private def flagSplitLog (x : centralSplitFunctions s hs) : Flag[x] →* Multiplicative (I → ℝ) where
  toFun p := Multiplicative.ofAdd fun q ↦ (log[x, q] p).toAdd / dim[q]
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext q
    change (log[x, q] (1 : Flag[x])).toAdd / dim[q] = 0
    rw [map_one]
    exact zero_div _
  map_mul' p p' := by
    apply Multiplicative.toAdd.injective
    funext q
    change (log[x, q] (p * p')).toAdd / dim[q] =
      (log[x, q] p).toAdd / dim[q] + (log[x, q] p').toAdd / dim[q]
    rw [map_mul]
    exact add_div _ _ _

/-- On each inducing block the character uses the absolute determinant
to the power given by the scalar split parameter divided by the block dimension. -/
def centralOrdinaryFlagParameterCharacter (x : centralSplitFunctions s hs)
    (ν : Module.Dual ℂ (G).splitSpace) : Flag[x] →* ℂˣ :=
  NormalizedParabolic.parameterCharacter (flagSplitLog hs x)
    ((ν.restrictScalars ℝ).comp ((L).comp (E).symm.toLinearMap))

theorem centralOrdinaryFlagParameterCharacter_apply (x : centralSplitFunctions s hs)
    (ν : Module.Dual ℂ (G).splitSpace) (p : Flag[x]) :
    (centralOrdinaryFlagParameterCharacter hs hpos mu hmu hlen hform x ν p : ℂ) =
      Complex.exp (∑ q : I, ((log[x, q] p).toAdd / dim[q] : ℝ) •
        centralSignSplitCoordinate hs hpos mu hmu hlen hform ν q) := by
  rw [centralOrdinaryFlagParameterCharacter, NormalizedParabolic.parameterCharacter_apply]
  let v : I → ℝ := fun q ↦ (log[x, q] p).toAdd / dim[q]
  let F := (ν.restrictScalars ℝ).comp ((L).comp (E).symm.toLinearMap)
  have hv : ∑ q : I, v q • (Pi.single q 1 : I → ℝ) = v := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using Finset.univ_sum_single v
  change Complex.exp (F v) = Complex.exp _
  conv_lhs => rw [← hv, map_sum]
  simp only [map_smul]
  rfl

/-- The determinant inducing character is continuous in the defining
matrix of the flag stabilizer. -/
theorem centralOrdinaryFlagParameterCharacter_continuous {D : Type*} [TopologicalSpace D]
    (x : centralSplitFunctions s hs) (ν : Module.Dual ℂ (G).splitSpace) (p : D → Flag[x])
    (hp : Continuous (fun u ↦ ((C)⁻¹).val * (p u).val.val * (C).val)) :
    Continuous (fun u ↦ centralOrdinaryFlagParameterCharacter hs hpos mu hmu hlen hform x ν (p u)) := by
  apply Units.isOpenEmbedding_val.continuous_iff.mpr
  change Continuous (fun u ↦ (centralOrdinaryFlagParameterCharacter hs hpos mu hmu hlen hform x ν (p u) : ℂ))
  simp only [centralOrdinaryFlagParameterCharacter_apply]
  refine Complex.continuous_exp.comp (continuous_finsetSum _ fun q _ ↦ ?_)
  exact ((centralFlagGradeLogAbsDet_continuous hs x.val _ p hp).div_const _).smul continuous_const

/-- The continuous inducing character is trivial on the compact intersection. -/
theorem centralOrdinaryFlagParameterCharacter_eq_one_of_orthogonal
    (x : centralSplitFunctions s hs) (ν : Module.Dual ℂ (G).splitSpace)
    (p : Flag[x]) (hp : p.val.val.transpose * p.val.val = 1) :
    centralOrdinaryFlagParameterCharacter hs hpos mu hmu hlen hform x ν p = 1 := by
  apply Units.ext
  rw [centralOrdinaryFlagParameterCharacter_apply]
  simp only [centralFlagGradeLogAbsDet_eq_zero_of_orthogonal hs _ _ p hp, zero_div, zero_smul,
    Finset.sum_const_zero, Complex.exp_zero, Units.val_one]

/-- The differential of the continuous character on the real flag parabolic
agrees with the entire complex inducing parameter on the actual split projection. -/
theorem centralOrdinaryFlagParameterCharacter_hasDerivAt
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (ν : Module.Dual ℂ (G).splitSpace) (f : ℝ → Flag[x]) (Y : spR) (h₀ : f 0 = 1)
    (hY : HasDerivAt (fun t ↦ ((C)⁻¹).val * (f t).val.val * (C).val)
      (((C)⁻¹).val * Y.val * (C).val) 0) :
    HasDerivAt (fun t ↦ (centralOrdinaryFlagParameterCharacter hs hpos mu hmu hlen hform x ν (f t) : ℂ))
      (ν (J.splitProjection ((1 : ℂ) ⊗ₜ[ℝ] Y))) 0 := by
  let U := J.splitProjection ((1 : ℂ) ⊗ₜ[ℝ] Y)
  let u (q : I) := centralSignSplitProjection hs hpos mu hmu hlen hform q U
  let c (q : I) := centralSignSplitCoordinate hs hpos mu hmu hlen hform ν q
  obtain ⟨e, he⟩ := centralOrdinarySplitProjection_exists_realSplit hs hpos mu hmu hlen hform J Y
  have hU : U = (L) e := Subtype.ext (Subtype.ext he)
  have hu (q : I) : u q = ((E) e q : ℝ) := by
    change (centralRealSplitCoordinates s hs U.val.val).val
      (.inl (centralSplitAxisRepresentative s q)) (.inl (centralSplitAxisRepresentative s q)) = _
    change U.val.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs e at he
    rw [he, centralRealSplitCoordinates_split, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
    rfl
  have hν : ν U = ∑ q : I, (u q).re • c q := by
    simp only [hu, Complex.ofReal_re, hU]
    let F := (ν.restrictScalars ℝ).comp ((L).comp (E).symm.toLinearMap)
    have h : ∑ q : I, (E) e q • (Pi.single q 1 : I → ℝ) = (E) e := by
      simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using Finset.univ_sum_single ((E) e)
    have hF := congrArg F h
    simp only [map_sum, map_smul] at hF
    have hFe : F ((E) e) = ν ((L) e) := by
      change ν ((L) ((E).symm ((E) e))) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [hFe] at hF
    exact hF.symm
  have hd (q : I) : HasDerivAt (fun t ↦ ((log[x, q] (f t)).toAdd / dim[q] : ℝ) • c q)
      ((u q).re • c q) 0 := by
    have hq : dim[q] ≠ 0 := by
      rw [centralSplitAxis_fiber_card s hs q]
      split <;> norm_num
    have h := (centralOrdinaryFlagLogAbsDet_splitProjection hs hpos mu hmu hlen hform
      J x hx q f Y h₀ hY).div_const (dim[q])
    change HasDerivAt (fun t ↦ (log[x, q] (f t)).toAdd / dim[q]) (dim[q] * (u q).re / dim[q]) 0 at h
    rw [mul_div_cancel_left₀ _ hq] at h
    exact h.smul_const (c q)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun q _ ↦ hd q)
  have hz : (∑ q : I, ((log[x, q] (f 0)).toAdd / dim[q] : ℝ) • c q) = 0 := by
    simp only [h₀, map_one]
    change (∑ q : I, ((0 : ℝ) / dim[q]) • c q) = 0
    simp
  have h := hsum.cexp
  rw [hz, Complex.exp_zero, one_mul, ← hν] at h
  simpa only [centralOrdinaryFlagParameterCharacter_apply, c, U] using h

/-- Every real tangent of the prescribed ordinary parabolic has an exponential
in the real flag on which the character differentiates to the algebraic
continuous inducing differential. -/
theorem centralOrdinaryFlagParameterCharacter_diff_ordinary
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (ν : Module.Dual ℂ (G).splitSpace) (Y : J.outerRealParabolic) :
    let Z : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    ∃ a : Multiplicative ℝ →* Flag[x],
      (∀ t : ℝ, (a (Multiplicative.ofAdd t)).val.val = NormedSpace.exp (t • Y.val.val)) ∧
      HasDerivAt (fun t ↦ (centralOrdinaryFlagParameterCharacter hs hpos mu hmu hlen hform x ν
        (a (Multiplicative.ofAdd t)) : ℂ)) ((J.data.outerSplit.character ν).differential Z) 0 := by
  dsimp only
  have hY := Y.property
  change (1 : ℂ) ⊗ₜ[ℝ] Y.val ∈ J.data.outer.parabolicData.parabolic at hY
  rw [centralOrdinaryParabolic_eq_splitFlag hs hpos mu hmu hlen hform J x hx] at hY
  obtain ⟨a, ha⟩ := exists_centralRealSplitFlagExponential hs x.val Y.val
    ((centralSplitParabolic_realMatrix hs x.val Y.val).mp hY)
  refine ⟨a, ha, ?_⟩
  rw [J.data.outerSplit.differential, J.outer_split]
  apply centralOrdinaryFlagParameterCharacter_hasDerivAt hs hpos mu hmu hlen hform J x hx ν
    (fun t ↦ a (Multiplicative.ofAdd t)) Y.val (map_one a)
  have h : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Y.val.val)) Y.val.val 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const Y.val.val (0 : ℝ)
  simpa only [ha] using (h.const_mul ((C)⁻¹).val).mul_const (C).val

end ClassicalFPP.SectionFour

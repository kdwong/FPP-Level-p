import ClassicalFPP.SectionFourCentralCorootCoordinates
import ClassicalFPP.SectionFourOrdinaryFlagComparison
import ClassicalFPP.SectionFourCentralOrdinarySplitProjection

/-! Dominance of the ordinary parameter in the signed split coordinates. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {r s j b : ℕ} (hs : 2 * s ≤ r) (hpos : 0 < s)
    (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
private local instance (n : ℕ) : Module.Finite ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  inferInstance

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "bCartan" => centralCommonCartan s hs
local notation "z" => centralCommonCartanCoordinates s hs
local notation "w" x => OrdinaryInduction.splitDiagonalWeights (R := ℝ) x

/-- The real coordinate row of the continuous parameter extended to the
full common Cartan by the split projection. -/
def centralOrdinaryParameterRow
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (i : Fin r) : ℝ :=
  (ν (J.splitProjection ((z).symm (Pi.single i 1)).val)).re

/-- A real diagonal Cartan row pairs with the continuous parameter by
the sum of the products of its coordinates with the parameter row. -/
theorem centralOrdinaryParameterRow_apply
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (v : Fin r → ℝ) :
    (ν (J.splitProjection ((z).symm (fun i ↦ (v i : ℂ))).val)).re =
      ∑ i, v i * centralOrdinaryParameterRow hs hpos η hη hlen hform J ν i := by
  let F : (Fin r → ℂ) →ₗ[ℂ] ℂ :=
    ν.comp (J.splitProjection.comp ((bCartan).incl.toLinearMap.comp (z).symm.toLinearMap))
  have h : (fun i ↦ (v i : ℂ)) = ∑ i, (v i : ℂ) • (Pi.single i 1 : Fin r → ℂ) := by
    rw [← Finset.univ_sum_single (fun i ↦ (v i : ℂ))]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  change (F (fun i ↦ (v i : ℂ))).re = _
  rw [h, map_sum]
  simp only [map_smul, Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rfl

private theorem signedDiagonal_re (v : Fin r → ℝ) (p : Fin r ⊕ Fin r) :
    (nativeSignedDiagonal (fun i ↦ (v i : ℂ)) p).re = (w v) p := by
  cases p <;> simp [nativeSignedDiagonal, OrdinaryInduction.splitDiagonalWeights]

private theorem ordinaryCoroot_projection_zero_of_grading_zero
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (β : (bCartan).root) (hβ : β.1 J.ordinaryGrading = 0) :
    J.splitProjection (IsKilling.coroot β.1).val = 0 := by
  obtain ⟨U, hU, hU0⟩ := β.1.exists_ne_zero
  have hUl : U ∈ (G).levi := by
    rw [← J.ordinaryGrading_levi]
    change ⁅J.ordinaryGrading.val, U⁆ = 0
    have he := IsKilling.lie_eq_smul_of_mem_rootSpace hU J.ordinaryGrading
    rw [hβ, zero_smul] at he
    exact he
  have hroot (Y : (G).splitSpace) : β.1 Y.val = 0 := by
    have hθ := Module.End.mem_eigenspace_iff.mp Y.property
    change (G).thetaCartan Y.val = (-1 : ℂ) • Y.val at hθ
    rw [neg_one_smul] at hθ
    have h := (G).split_central ⟨U, hUl⟩ Y.val hθ
    have he := IsKilling.lie_eq_smul_of_mem_rootSpace hU Y.val
    exact (smul_eq_zero.mp (he.symm.trans h)).resolve_right hU0
  let Z := J.splitProjection (IsKilling.coroot β.1).val
  have horth (Y : (G).splitSpace) :
      killingForm ℂ _ ((G).splitInclusion Z) ((G).splitInclusion Y) = 0 := by
    rw [← J.splitProjection_orthogonal (IsKilling.coroot β.1).val Y]
    change LieModule.traceForm ℂ (bCartan) _ (IsKilling.coroot β.1) Y.val = 0
    rw [IsKilling.traceForm_coroot, hroot, smul_zero, smul_zero]
  have hproj := centralOriginalSplitProjection_eq_zero_of_killing s hs hpos η hη hlen hform
    ((G).splitInclusion Z) horth
  have he : centralOriginalSplitProjection s hs hpos η hη hlen hform
        ((G).splitInclusion Z) = Z := by
    apply Subtype.ext
    change (centralOriginalSplitProjection s hs hpos η hη hlen hform Z.val.val).val = Z.val
    rw [centralOriginalSplitProjection_cartan]
    exact congrArg Subtype.val ((G).splitPart_id Z)
  exact he.symm.trans hproj

/-- Strict inequalities in the continuous row imply the same strict
inequalities in the signed grading that defines the ordinary flag.
Thus the assertion includes parameters on the walls of the chamber. -/
theorem centralOrdinaryGrading_strict_of_parameterRow
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν)
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (p q : Fin r ⊕ Fin r)
    (hpq : (w (centralOrdinaryParameterRow hs hpos η hη hlen hform J ν)) p <
      (w (centralOrdinaryParameterRow hs hpos η hη hlen hform J ν)) q) :
    (w x.val) p < (w x.val) q := by
  let u := centralOrdinaryParameterRow hs hpos η hη hlen hform J ν
  have hpq' : p ≠ q := fun e ↦ (ne_of_lt hpq) (congrArg (w u) e)
  let v := integerSymplecticRoot p q
  have hv : v ∈ integerSymplecticRootSet r :=
    Finset.mem_image.mpr ⟨(p, q),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hpq'⟩, rfl⟩
  obtain ⟨β, hβ⟩ := centralCommon_exists_root_of_integerWord s hs v hv
  have hw (m : Fin r → ℝ) :
      (∑ i, (v i : ℝ) * m i) = (w m) p - (w m) q := by
    have h := congrArg Complex.re
      (integerCoordinateFunctional_root z p q ((z).symm (fun i ↦ (m i : ℂ))))
    simp only [integerCoordinateFunctional_apply, LinearEquiv.apply_symm_apply, Complex.re_sum,
      Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, signedDiagonal_re] at h
    exact h
  have hneg : (∑ i, (v i : ℝ) * u i) < 0 := by rw [hw]; exact sub_neg.mpr hpq
  have hsq : 0 < ∑ i, (v i : ℝ) ^ 2 := by
    have hv0 : ∃ i, v i ≠ 0 := by
      by_contra! hv0
      simp [hv0] at hneg
    obtain ⟨i, hi⟩ := hv0
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hi)⟩
  let i₀ : Fin r := ⟨0, by omega⟩
  let k : ℝ := 2 / (∑ i, (v i : ℝ) ^ 2)
  have hk : 0 < k := div_pos (by norm_num) hsq
  have hC : IsKilling.coroot β.1 = (z).symm (fun i ↦ ((k * v i : ℝ) : ℂ)) := by
    apply (z).injective
    rw [(z).apply_symm_apply, centralCommonCartan_coroot_coordinates s hs i₀ β v hβ]
    funext i
    dsimp only [k]
    push_cast
    rfl
  have hpair : (ν (J.splitProjection (IsKilling.coroot β.1).val)).re < 0 := by
    rw [hC, centralOrdinaryParameterRow_apply hs hpos η hη hlen hform]
    change ∑ i, (k * (v i : ℝ)) * u i < 0
    simpa only [mul_assoc, ← Finset.mul_sum] using mul_neg_of_pos_of_neg hk hneg
  have hgrading (H : bCartan) (hH : H.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x) :
      z H = fun i ↦ (x.val i : ℂ) := by
    funext i
    rw [centralCommonCartanCoordinates_apply, hH, centralCommonCoordinates_realSplit,
      Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
  have hβx : (β.1 J.ordinaryGrading).re = (w x.val) p - (w x.val) q := by
    rw [hβ, integerCoordinateFunctional_apply, hgrading J.ordinaryGrading hx]
    simpa only [Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hw x.val
  have hle : (β.1 J.ordinaryGrading).re ≤ 0 := by
    by_contra! hh
    exact (not_le_of_gt hpair) (hν β hh)
  have hne : (w x.val) p ≠ (w x.val) q := by
    -- The zero roots of the chosen grading belong to its ordinary Levi.
    -- Their coroots project to zero on the split centre.
    intro h
    have hz : (β.1 J.ordinaryGrading).re = 0 := by rw [hβx, h, sub_self]
    have hz' : β.1 J.ordinaryGrading = 0 :=
      Complex.ext hz (J.ordinaryGrading_roots_real β)
    have ht := ordinaryCoroot_projection_zero_of_grading_zero hs hpos η hη hlen hform J β hz'
    rw [ht, map_zero, Complex.zero_re] at hpair
    exact (lt_irrefl _ hpair)
  rw [hβx, sub_nonpos] at hle
  exact lt_of_le_of_ne hle hne

/-- The flag defined by the continuous parameter is coarser than the
actual ordinary flag used for the prescribed induction. -/
theorem centralOrdinaryFlag_le_parameterFlag
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν)
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x) :
    centralRealSplitFlagParabolic hs x.val ≤ centralRealSplitFlagParabolic hs
      (centralOrdinaryParameterRow hs hpos η hη hlen hform J ν) :=
  centralRealSplitFlagParabolic_le_of_signedComparisons hs _ _
    (centralOrdinaryGrading_strict_of_parameterRow hs hpos η hη hlen hform J ν hν x hx)

/-- If the positive cut of the continuous row selects the moving lines,
the ordinary flag is contained in the moving flag. The grading of the
ordinary flag can be any grading defining the given dominant chamber. -/
theorem centralOrdinaryFlag_le_moving_of_parameterCutoff
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν)
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (E : Finset (centralOrdinaryLineIndices (n := r) s)) (h : ℝ) (hh : 0 < h)
    (hu : ∀ i, 0 ≤ centralOrdinaryParameterRow hs hpos η hη hlen hform J ν i)
    (hE : (centralMovingLineSplitFunctions hs E).val = fun i ↦
      if h ≤ centralOrdinaryParameterRow hs hpos η hη hlen hform J ν i then 1 else 0) :
    centralRealSplitFlagParabolic hs x.val ≤ centralMovingLineParabolicGroup hs E :=
  (centralOrdinaryFlag_le_parameterFlag hs hpos η hη hlen hform J ν hν x hx).trans
    (centralRealSplitFlagParabolic_le_moving hs E _ hu h hh hE)

/-- On an ordinary line the continuous row is the real exponent
defined by the inducing datum. -/
theorem centralOrdinaryParameterRow_line
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace)
    (q : centralOrdinaryLineIndices (n := r) s) :
    centralOrdinaryParameterRow hs hpos η hη hlen hform J ν (signOrdinaryLineAxis s hs q) =
      (centralSignSplitCoordinate hs hpos η hη hlen hform ν q.val).re := by
  let i := signOrdinaryLineAxis s hs q
  let d := (centralSplitFunctionEquiv s hs).symm (Pi.single q.val (1 : ℝ))
  let H := centralOriginalRealSplitElement s hs hpos η hη hlen hform d
  have hd (a : Fin r) : centralSplitAxis s hs a = q.val ↔ a = i := by
    rw [centralSplitAxis_eq_iff]
    exact or_iff_left_of_imp (fun h ↦ (not_lt_of_ge q.property h.1).elim)
  have hH : z H.val = Pi.single i 1 := by
    funext a
    rw [centralCommonCartanCoordinates_apply]
    change (centralCommonCoordinates s hs ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)).val
      (.inl a) (.inl a) = _
    rw [centralCommonCoordinates_realSplit, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
    change (((Pi.single q.val 1 : Fin (r - s) → ℝ) (centralSplitAxis s hs a) : ℝ) : ℂ) =
      (Pi.single i 1 : Fin r → ℂ) a
    by_cases ha : a = i
    · rw [(hd a).mpr ha, ha]
      simp
    · simp [Pi.single_apply, mt (hd a).mp ha, ha]
  have he : (z).symm (Pi.single i 1) = H.val :=
    (z).symm_apply_eq.mpr hH.symm
  have hJ : J.splitProjection H.val.val = H := by
    apply Subtype.ext
    exact (J.splitProjection_cartan H.val).trans
      (congrArg Subtype.val ((G).splitPart_id H))
  change (ν (J.splitProjection ((z).symm (Pi.single i 1)).val)).re = (ν H).re
  rw [he, hJ]

end ClassicalFPP.SectionFour


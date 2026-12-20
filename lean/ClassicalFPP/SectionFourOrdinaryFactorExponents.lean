import ClassicalFPP.SectionFourOrdinaryFlagDominance
import ClassicalFPP.SectionFourCentralPairedCircleParameter
import ClassicalFPP.SectionFourOrdinarySplitProjectionTrace

/-! Per-axis continuous exponents of the prescribed ordinary datum. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical Matrix.Norms.Operator TensorProduct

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
local notation "z" => centralCommonCartanCoordinates s hs

/-- On a discrete plane the continuous exponent on either axis is half
the value on the scalar direction. Restoring the compact parameter
adds one half on the first axis and subtracts one half on its partner. -/
theorem centralOrdinaryPlane_parameter_coordinates
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (q : Fin (r - s)) (hq : q.val < s) :
    let a := centralSplitAxisRepresentative s q
    let t := (centralSignSplitCoordinate hs hpos η hη hlen hform ν q).re / 2
    let Λ := (G).lambda + ν.comp (J.splitProjection.comp (G).cartan.incl.toLinearMap)
    (centralOrdinaryParameterRow hs hpos η hη hlen hform J ν a = t ∧
      centralOrdinaryParameterRow hs hpos η hη hlen hform J ν a.rev = t) ∧
    ((Λ ((z).symm (Pi.single a 1))).re = t + 1 / 2 ∧
      (Λ ((z).symm (Pi.single a.rev 1))).re = t - 1 / 2) := by
  dsimp only
  let a := centralSplitAxisRepresentative s q
  let A := (z).symm (Pi.single a 1)
  let B := (z).symm (Pi.single a.rev 1)
  let d := (centralSplitFunctionEquiv s hs).symm (Pi.single q (1 : ℝ))
  let H := centralOriginalRealSplitElement s hs hpos η hη hlen hform d
  let K := centralOriginalPairedCartan s hs hpos η hη hlen hform a hq
  have hne : a ≠ a.rev := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_rev, a, centralSplitAxisRepresentative, Fin.val_mk] at hv
    omega
  have hsum : A + B = H.val := by
    apply (z).injective
    rw [map_add, show z A = Pi.single a 1 from (z).apply_symm_apply _,
      show z B = Pi.single a.rev 1 from (z).apply_symm_apply _]
    funext i
    rw [centralCommonCartanCoordinates_apply]
    change (Pi.single a 1 : Fin r → ℂ) i + (Pi.single a.rev 1 : Fin r → ℂ) i =
      (centralCommonCoordinates s hs ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)).val
        (.inl i) (.inl i)
    rw [centralCommonCoordinates_realSplit, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
    change _ = (((Pi.single q 1 : Fin (r - s) → ℝ) (centralSplitAxis s hs i) : ℝ) : ℂ)
    have hi : centralSplitAxis s hs i = q ↔ i = a ∨ i = a.rev := by
      rw [centralSplitAxis_eq_iff]
      simp only [hq, true_and, a]
    by_cases ha : i = a
    · subst i
      simp [Pi.single_apply, hi, hne]
    · by_cases hb : i = a.rev
      · subst i
        simp [Pi.single_apply, hi, Ne.symm hne]
      · simp [hi, ha, hb]
  have hdiff : A - B = K := by
    apply (z).injective
    rw [map_sub, show z A = Pi.single a 1 from (z).apply_symm_apply _,
      show z B = Pi.single a.rev 1 from (z).apply_symm_apply _]
    have hK : z K = fun i ↦ (centralCircleCoordinates a i : ℂ) := by
      funext i
      rw [centralCommonCartanCoordinates_apply]
      have he : K.val = originalNativeParameterElement r (centralCircleCoordinates a) := by
        change ((centralPairedCartanDirection a).val :
          ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) = _
        rw [centralPairedCartanDirection_parameter]
      rw [he, centralCommonCoordinates_parameter s hs _ (centralCircleCoordinates_paired s hs a hq),
        Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
    rw [hK]
    funext i
    simp only [centralCircleCoordinates, Pi.sub_apply, Complex.ofReal_sub, Pi.single_apply]
    split_ifs <;> norm_num
  have hH : J.splitProjection H.val.val = H := by
    apply Subtype.ext
    exact (J.splitProjection_cartan H.val).trans
      (congrArg Subtype.val ((G).splitPart_id H))
  have hK : J.splitProjection K.val = 0 := by
    apply Subtype.ext
    have hfix : (G).thetaCartan K = K :=
      centralOriginalPairedCartan_theta_fixed s hs hpos η hη hlen hform a hq
    change (J.splitProjection K.val).val = 0
    rw [J.splitProjection_cartan K, hfix, sub_self, smul_zero]
  let f : (G).cartan →ₗ[ℂ] ℂ := ν.comp (J.splitProjection.comp ((G).cartan.incl.toLinearMap))
  have h₁ : (f A).re + (f B).re = (ν H).re := by
    have he := congrArg (fun X : (G).cartan ↦ (f X).re) hsum
    change (f (A + B)).re = (ν (J.splitProjection H.val.val)).re at he
    rw [map_add, Complex.add_re, hH] at he
    exact he
  have h₂ : (f A).re - (f B).re = 0 := by
    have he := congrArg (fun X : (G).cartan ↦ (f X).re) hdiff
    change (f (A - B)).re = (ν (J.splitProjection K.val)).re at he
    rw [map_sub, Complex.sub_re, hK, map_zero, Complex.zero_re] at he
    exact he
  have hsθ := Module.End.mem_eigenspace_iff.mp H.property
  change (G).thetaCartan H.val = (-1 : ℂ) • H.val at hsθ
  have hcompact : (G).compactLift H.val = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    change ((((G).compactLift H.val : (originalNativeCompactWeightData r).h) :
      (originalSymplecticCartanPair r).k) :
        ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) = 0
    rw [(G).compactLift_include]
    simp [hsθ]
  have hLamH : (G).lambda H.val = 0 := by
    change originalNativeCompactWeight r (fun i ↦ (signedContent η i : ℂ))
      ((G).compactLift H.val) = 0
    rw [hcompact, map_zero]
  have hLamK : (G).lambda K = 1 :=
    (centralOriginalPairedCartan_parameters s hs hpos η hη hlen hform a hq).1
  have hLamsum : ((G).lambda A).re + ((G).lambda B).re = 0 := by
    have he := congrArg (fun X : (G).cartan ↦ ((G).lambda X).re) hsum
    simpa only [map_add, Complex.add_re, hLamH, Complex.zero_re] using he
  have hLamdiff : ((G).lambda A).re - ((G).lambda B).re = 1 := by
    have he := congrArg (fun X : (G).cartan ↦ ((G).lambda X).re) hdiff
    simpa only [map_sub, Complex.sub_re, hLamK, Complex.one_re] using he
  change ((f A).re = (ν H).re / 2 ∧ (f B).re = (ν H).re / 2) ∧
    (((G).lambda + f) A).re = (ν H).re / 2 + 1 / 2 ∧
    (((G).lambda + f) B).re = (ν H).re / 2 - 1 / 2
  simp only [LinearMap.add_apply, Complex.add_re]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- On a discrete plane the two continuous coordinates have the same
value, with the normalization by the real scalar direction. -/
theorem centralOrdinaryParameterRow_plane
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (q : Fin (r - s)) (hq : q.val < s) :
    let a := centralSplitAxisRepresentative s q
    let t := (centralSignSplitCoordinate hs hpos η hη hlen hform ν q).re / 2
    centralOrdinaryParameterRow hs hpos η hη hlen hform J ν a = t ∧
      centralOrdinaryParameterRow hs hpos η hη hlen hform J ν a.rev = t :=
  (centralOrdinaryPlane_parameter_coordinates hs hpos η hη hlen hform J ν q hq).1

/-- The inducing exponent per positive axis is the scalar parameter
on a line and half the scalar parameter on a discrete plane. -/
def centralOrdinaryFactorExponent (ν : Module.Dual ℂ (G).splitSpace) (q : Fin (r - s)) : ℝ :=
  (centralSignSplitCoordinate hs hpos η hη hlen hform ν q).re / (if q.val < s then 2 else 1)

/-- The continuous parameter on the split projection is the sum of
the traces of the ordinary diagonal blocks, weighted by their scalar
parameters divided by the block dimensions. This identity is complex
linear in the ambient tangent. -/
theorem centralOrdinarySplitParameter_eq_weighted_trace
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (ν : Module.Dual ℂ (G).splitSpace) (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :
    ν (J.splitProjection X) =
      ∑ i : Fin r, (centralSignSplitCoordinate hs hpos η hη hlen hform ν (centralSplitAxis s hs i) /
        (Fintype.card {a : Fin r // centralSplitAxis s hs a = centralSplitAxis s hs i} : ℂ)) *
        (centralRealSplitCoordinates s hs X).val (.inl i) (.inl i) := by
  let q := centralSplitAxis s hs
  let Φ := centralRealSplitCoordinates s hs
  let c := centralSignSplitCoordinate hs hpos η hη hlen hform ν
  let m (j : Fin (r - s)) : ℂ := Fintype.card {a : Fin r // q a = j}
  let a := centralSignSplitProjection hs hpos η hη hlen hform
  let E := centralSplitFunctionEquiv s hs
  let L := centralOriginalRealSplitLinear s hs hpos η hη hlen hform
  let p (i : Fin r) : (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ (Φ X).val (.inl i) (.inl i)
      map_add' X Y := by rw [map_add]; rfl
      map_smul' t X := by rw [map_smul]; rfl }
  let f := ν.comp J.splitProjection
  let g := ∑ i : Fin r, (c (q i) / m (q i)) • p i
  have hg (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :
      g X = ∑ i : Fin r, c (q i) / m (q i) * (Φ X).val (.inl i) (.inl i) := by
    simp only [g, p, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul]
  change f X = _
  rw [← hg X]
  have hreal (Y : LieAlgebra.Symplectic.sp (Fin r) ℝ) : f ((1 : ℂ) ⊗ₜ[ℝ] Y) = g (1 ⊗ₜ[ℝ] Y) := by
    let Y₁ := (1 : ℂ) ⊗ₜ[ℝ] Y
    let U := J.splitProjection Y₁
    obtain ⟨d, hd⟩ := centralOrdinarySplitProjection_exists_realSplit hs hpos η hη hlen hform J Y
    have hU : U = L d := Subtype.ext (Subtype.ext hd)
    have ha (j : Fin (r - s)) : a j U = ((E d j : ℝ) : ℂ) := by
      change (Φ U.val.val).val (.inl (centralSplitAxisRepresentative s j))
        (.inl (centralSplitAxisRepresentative s j)) = _
      change U.val.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d at hd
      rw [hd, centralRealSplitCoordinates_split, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
      rfl
    have hν : ν U = ∑ j : Fin (r - s), a j U * c j := by
      simp only [ha]
      let F := (ν.restrictScalars ℝ).comp (L.comp E.symm.toLinearMap)
      have h : ∑ j : Fin (r - s), E d j • (Pi.single j 1 : Fin (r - s) → ℝ) = E d := by
        simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using Finset.univ_sum_single (E d)
      have hF := congrArg F h
      simp only [map_sum, map_smul] at hF
      rw [hU]
      change ν (L d) = ∑ j : Fin (r - s), E d j • F (Pi.single j 1)
      rw [hF]
      change ν (L d) = ν (L (E.symm (E d)))
      rw [E.symm_apply_apply]
    change ν U = g Y₁
    rw [hν, hg Y₁, ← Fintype.sum_fiberwise q]
    apply Finset.sum_congr rfl
    intro j _
    have hm : m j ≠ 0 := by
      change (Fintype.card {a : Fin r // centralSplitAxis s hs a = j} : ℂ) ≠ 0
      rw [centralSplitAxis_fiber_card s hs j]
      split <;> norm_num
    have htrace := centralOrdinarySplitProjection_mul_dim_eq_trace hs hpos η hη hlen hform J j Y
    change m j * a j U = ∑ i : {i : Fin r // q i = j}, (Φ Y₁).val (.inl i.val) (.inl i.val) at htrace
    calc
      a j U * c j = (c j / m j) * (m j * a j U) := by field_simp [hm] <;> ring
      _ = ∑ i : {i : Fin r // q i = j}, c (q i.val) / m (q i.val) *
          (Φ Y₁).val (.inl i.val) (.inl i.val) := by
        rw [htrace, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [i.property]
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add X Y hX hY => simp only [map_add, hX, hY]
  | tmul t Y =>
    rw [show t ⊗ₜ[ℝ] Y = t • ((1 : ℂ) ⊗ₜ[ℝ] Y) by
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul, hreal Y]

/-- For a real continuous parameter the weighted trace coefficients are
the nonnegative-axis exponents used in the associated flag inductions. -/
theorem centralOrdinarySplitParameter_eq_exponent_trace
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (ν : Module.Dual ℂ (G).splitSpace)
    (hν : ∀ q, (centralSignSplitCoordinate hs hpos η hη hlen hform ν q).im = 0)
    (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :
    ν (J.splitProjection X) =
      ∑ i : Fin r, (centralOrdinaryFactorExponent hs hpos η hη hlen hform ν (centralSplitAxis s hs i) : ℂ) *
        (centralRealSplitCoordinates s hs X).val (.inl i) (.inl i) := by
  rw [centralOrdinarySplitParameter_eq_weighted_trace hs hpos η hη hlen hform J ν]
  apply Finset.sum_congr rfl
  intro i _
  let q := centralSplitAxis s hs i
  have hc : ((centralSignSplitCoordinate hs hpos η hη hlen hform ν q).re : ℂ) =
      centralSignSplitCoordinate hs hpos η hη hlen hform ν q :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using (hν q).symm)
  change (centralSignSplitCoordinate hs hpos η hη hlen hform ν q /
    (Fintype.card {a : Fin r // centralSplitAxis s hs a = q} : ℂ)) * _ =
    (centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q : ℂ) * _
  rw [centralSplitAxis_fiber_card s hs q, centralOrdinaryFactorExponent, Complex.ofReal_div, hc]
  split <;> norm_num

/-- Every entry of the projected parameter row is the per-axis exponent
of its actual ordinary inducing factor. -/
theorem centralOrdinaryParameterRow_eq_factorExponent
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) :
    centralOrdinaryParameterRow hs hpos η hη hlen hform J ν =
      ((centralSplitFunctionEquiv s hs).symm
        (centralOrdinaryFactorExponent hs hpos η hη hlen hform ν)).val := by
  funext i
  let q := centralSplitAxis s hs i
  change _ = centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q
  have hi := (centralSplitAxis_eq_iff s hs q i).mp rfl
  by_cases hq : q.val < s
  · obtain ⟨ha, hb⟩ := centralOrdinaryParameterRow_plane hs hpos η hη hlen hform J ν q hq
    simp only [centralOrdinaryFactorExponent, if_pos hq]
    rcases hi with he | ⟨_, he⟩
    · exact he.symm ▸ ha
    · exact he.symm ▸ hb
  · have he : i = centralSplitAxisRepresentative s q := hi.resolve_right fun h ↦ hq h.1
    let q' : centralOrdinaryLineIndices (n := r) s := ⟨q, Nat.le_of_not_gt hq⟩
    have hi' : i = signOrdinaryLineAxis s hs q' := he
    rw [hi', centralOrdinaryParameterRow_line hs hpos η hη hlen hform J ν]
    simp [centralOrdinaryFactorExponent, hq, q']

/-- The continuous parameter after the compact quarter turns on the
ordinary factors of negative grading. Each turn acts on an entire
discrete plane or line. The chosen sign depends on the flag, so it is
defined at zero continuous exponents as well. -/
def centralOrdinaryPositiveParameter (x : centralSplitFunctions s hs)
    (ν : Module.Dual ℂ (G).splitSpace) : Module.Dual ℂ (G).splitSpace :=
  ∑ q : Fin (r - s),
    (if x.val (centralSplitAxisRepresentative s q) < 0 then
      -centralSignSplitCoordinate hs hpos η hη hlen hform ν q
    else centralSignSplitCoordinate hs hpos η hη hlen hform ν q) •
      centralSignSplitProjection hs hpos η hη hlen hform q

theorem centralOrdinaryPositiveParameter_coordinate (x : centralSplitFunctions s hs)
    (ν : Module.Dual ℂ (G).splitSpace) (q : Fin (r - s)) :
    centralSignSplitCoordinate hs hpos η hη hlen hform
      (centralOrdinaryPositiveParameter hs hpos η hη hlen hform x ν) q =
      if x.val (centralSplitAxisRepresentative s q) < 0 then
        -centralSignSplitCoordinate hs hpos η hη hlen hform ν q
      else centralSignSplitCoordinate hs hpos η hη hlen hform ν q := by
  let a (j : Fin (r - s)) :=
    if x.val (centralSplitAxisRepresentative s j) < 0 then
      -centralSignSplitCoordinate hs hpos η hη hlen hform ν j
    else centralSignSplitCoordinate hs hpos η hη hlen hform ν j
  unfold centralOrdinaryPositiveParameter centralSignSplitCoordinate
  rw [LinearMap.sum_apply]
  change (∑ j : Fin (r - s), a j * centralSignSplitCoordinate hs hpos η hη hlen hform
    (centralSignSplitProjection hs hpos η hη hlen hform j) q) = a q
  simp [centralSignSplitCoordinate_projection, mul_ite]

/-- Dominance in the prescribed signed flag determines the sign of every
nonzero exponent. The quarter turns therefore give the absolute
exponents of the original datum. -/
theorem centralOrdinaryPositiveParameter_exponent
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν)
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (q : Fin (r - s)) :
    centralOrdinaryFactorExponent hs hpos η hη hlen hform
      (centralOrdinaryPositiveParameter hs hpos η hη hlen hform x ν) q =
      |centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q| := by
  let i := centralSplitAxisRepresentative s q
  let e := centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q
  have hi : centralSplitAxis s hs i = q := (centralSplitAxis_eq_iff s hs q i).mpr (Or.inl rfl)
  have hrow : centralOrdinaryParameterRow hs hpos η hη hlen hform J ν i = e := by
    rw [centralOrdinaryParameterRow_eq_factorExponent hs hpos η hη hlen hform J ν]
    change centralOrdinaryFactorExponent hs hpos η hη hlen hform ν (centralSplitAxis s hs i) = e
    rw [hi]
  have hn (he : e < 0) : x.val i < 0 := by
    have h := centralOrdinaryGrading_strict_of_parameterRow hs hpos η hη hlen hform J ν hν x hx
      (.inl i) (.inr i) (by
        change centralOrdinaryParameterRow hs hpos η hη hlen hform J ν i <
          -centralOrdinaryParameterRow hs hpos η hη hlen hform J ν i
        rw [hrow]
        linarith)
    change x.val i < -x.val i at h
    linarith
  have hp (he : 0 < e) : 0 < x.val i := by
    have h := centralOrdinaryGrading_strict_of_parameterRow hs hpos η hη hlen hform J ν hν x hx
      (.inr i) (.inl i) (by
        change -centralOrdinaryParameterRow hs hpos η hη hlen hform J ν i <
          centralOrdinaryParameterRow hs hpos η hη hlen hform J ν i
        rw [hrow]
        linarith)
    change -x.val i < x.val i at h
    linarith
  unfold centralOrdinaryFactorExponent
  rw [centralOrdinaryPositiveParameter_coordinate]
  change (if x.val i < 0 then -centralSignSplitCoordinate hs hpos η hη hlen hform ν q
    else centralSignSplitCoordinate hs hpos η hη hlen hform ν q).re / _ = |e|
  by_cases hz : x.val i < 0
  · rw [if_pos hz, Complex.neg_re, neg_div]
    exact (abs_of_nonpos (not_lt.mp (fun he ↦ (not_lt_of_gt hz) (hp he)))).symm
  · rw [if_neg hz]
    exact (abs_of_nonneg (not_lt.mp (fun he ↦ hz (hn he)))).symm

/-- The ordinary real flag lies in the moving flag for the specified
dominant datum once its fixed discrete planes are below the positive
cutoff. The moving set is defined by the actual inducing exponents. -/
theorem centralOrdinaryFlag_le_moving_of_plane_bound
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν)
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (h : ℝ) (hh : 0 < h)
    (hnonneg : ∀ q, 0 ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q)
    (hplane : ∀ q : Fin (r - s), q.val < s →
      centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q < h) :
    centralRealSplitFlagParabolic hs x.val ≤ centralMovingLineParabolicGroup hs
      ((Finset.univ : Finset (centralOrdinaryLineIndices (n := r) s)).filter
        (fun q ↦ h ≤ (centralSignSplitCoordinate hs hpos η hη hlen hform ν q.val).re)) := by
  have hle := centralOrdinaryFlag_le_parameterFlag hs hpos η hη hlen hform J ν hν x hx
  rw [centralOrdinaryParameterRow_eq_factorExponent hs hpos η hη hlen hform J ν] at hle
  refine hle.trans ?_
  have hset :
      ((Finset.univ : Finset (centralOrdinaryLineIndices (n := r) s)).filter
        (fun q ↦ h ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q.val)) =
      ((Finset.univ : Finset (centralOrdinaryLineIndices (n := r) s)).filter
        (fun q ↦ h ≤ (centralSignSplitCoordinate hs hpos η hη hlen hform ν q.val).re)) := by
    ext q
    simp [centralOrdinaryFactorExponent, not_lt_of_ge q.property]
  rw [← hset]
  exact centralRealSplitFlagParabolic_le_moving_of_plane_bound hs _ hnonneg h hh hplane

/-- When the discrete planes lie below the positive cutoff, the
moving determinant twist has the prescribed differential on every
tangent of the actual ordinary parabolic. -/
theorem centralOrdinaryFlag_twist_differential_of_plane_bound
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν)
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (h : ℝ) (hh : 0 < h)
    (hnonneg : ∀ q, 0 ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q)
    (hplane : ∀ q : Fin (r - s), q.val < s →
      centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q < h)
    (v : ℂ) (X : J.outerRealParabolic) :
    let E := (Finset.univ : Finset (centralOrdinaryLineIndices (n := r) s)).filter
      (fun q ↦ h ≤ (centralSignSplitCoordinate hs hpos η hη hlen hform ν q.val).re)
    let Y : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] X.val, X.property⟩
    let ν' := ν + v • centralMovingLineDirection hs hpos η hη hlen hform E
    let j₀ := Subgroup.inclusion
      (centralOrdinaryFlag_le_moving_of_plane_bound hs hpos η hη hlen hform
        J ν hν x hx h hh hnonneg hplane)
    ∃ a : Multiplicative ℝ →* centralRealSplitFlagParabolic hs x.val,
      (∀ t : ℝ, (a (Multiplicative.ofAdd t)).val.val = NormedSpace.exp (t • X.val.val)) ∧
      HasDerivAt (fun t : ℝ ↦ ((centralMovingTwist hs E v).comp j₀ (a (Multiplicative.ofAdd t)) : ℂ))
        ((J.data.outerSplit.character ν').differential Y -
          (J.data.outerSplit.character ν).differential Y) 0 :=
  centralOrdinaryFlag_restrictedTwist_differential hs hpos η hη hlen hform J x hx _
    (centralOrdinaryFlag_le_moving_of_plane_bound hs hpos η hη hlen hform
      J ν hν x hx h hh hnonneg hplane) ν v X

/-- The prescribed deformation adds the common increment to each
selected line exponent and fixes the exponent on each discrete plane. -/
theorem centralOrdinaryFactorExponent_add_movingLineDirection
    (ν : Module.Dual ℂ (G).splitSpace) (E : Finset (centralOrdinaryLineIndices (n := r) s))
    (v : ℂ) (q : Fin (r - s)) :
    centralOrdinaryFactorExponent hs hpos η hη hlen hform
        (ν + v • centralMovingLineDirection hs hpos η hη hlen hform E) q =
      centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q +
        if q ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩ then v.re else 0 := by
  unfold centralOrdinaryFactorExponent
  rw [centralSignSplitCoordinate_add_movingLineDirection hs hpos η hη hlen hform, Complex.add_re]
  by_cases hq : q ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩
  · obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hq
    have ha' : a.val = q := ha
    have hp : ¬ q.val < s := by rw [← ha']; exact not_lt_of_ge a.property
    simp only [if_pos hq, if_neg hp, div_one]
  · simp only [if_neg hq, Complex.zero_re, add_zero]

/-- In the full row, the deformation adds the increment exactly
on the positive axes of the selected lines. -/
theorem centralOrdinaryParameterRow_add_movingLineDirection
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (E : Finset (centralOrdinaryLineIndices (n := r) s))
    (v : ℂ) (i : Fin r) :
    centralOrdinaryParameterRow hs hpos η hη hlen hform J
        (ν + v • centralMovingLineDirection hs hpos η hη hlen hform E) i =
      centralOrdinaryParameterRow hs hpos η hη hlen hform J ν i +
        v.re * (centralMovingLineSplitFunctions hs E).val i := by
  rw [centralOrdinaryParameterRow_eq_factorExponent hs hpos η hη hlen hform J,
    centralOrdinaryParameterRow_eq_factorExponent hs hpos η hη hlen hform J]
  let q := centralSplitAxis s hs i
  change centralOrdinaryFactorExponent hs hpos η hη hlen hform
        (ν + v • centralMovingLineDirection hs hpos η hη hlen hform E) q =
    centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q +
      v.re * (if q ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩ then (1 : ℝ) else 0)
  rw [centralOrdinaryFactorExponent_add_movingLineDirection]
  split_ifs <;> simp

end ClassicalFPP.SectionFour


import ClassicalFPP.CompactRootPairingSign
import ClassicalFPP.LeviWeylChamber

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

namespace ClassicalFPP.BottomLayerCartan

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "Φ" => Q.C.h.root
local notation "R" => Q.C.rootSystem
local notation "W" => Module.Dual ℂ Q.C.h
local notation "σ" => C.thetaRootPairingAut

local notation "i" => C.includeCompact
local notation "proj" => C.projectCompact

/-- The action of the Cartan involution on full weights is involutive. -/
theorem theta_smul_theta_smul (x : W) : (σ) • ((σ) • x) = x := by
  apply LinearMap.ext
  intro H
  change x (C.thetaCartan (C.thetaCartan H)) = x H
  rw [C.thetaCartan_involutive]

/-- Extension of a restricted weight by the compact projection is the mean of the weight and its Cartan conjugate. -/
theorem compact_project_weight_eq_mean (x : W) :
    (x.comp i).comp proj = (1 / 2 : ℂ) • (x + (σ) • x) := by
  apply LinearMap.ext
  intro H
  change x (i (proj H)) = (1 / 2 : ℂ) * (x H + x (C.thetaCartan H))
  have h : C.thetaCartan H = (2 : ℂ) • i (proj H) - H := rfl
  rw [h, map_sub, map_smul, smul_eq_mul]
  ring

/-- A fixed full weight is recovered from its compact restriction by the compact projection. -/
theorem theta_fixed_weight_extension {x : W} (hx : (σ) • x = x) :
    (x.comp i).comp proj = x := by
  rw [C.compact_project_weight_eq_mean, hx, ← two_smul ℂ, smul_smul,
    show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

/-- The real span of full roots is stable under the Cartan involution. -/
theorem theta_weight_in_rootSpan (x : W) (hx : x ∈ (R).rootSpan ℝ) :
    (σ) • x ∈ (R).rootSpan ℝ := by
  let l := ((σ).weightEquiv (R) (R)).toLinearMap.restrictScalars ℝ
  have hl : (R).rootSpan ℝ ≤ ((R).rootSpan ℝ).comap l := by
    rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    change (σ) • (R).root α ∈ (R).rootSpan ℝ
    rw [show (σ) • (R).root α = (R).root (C.thetaRootPerm α) from
      (C.thetaRootPerm_weight α).symm]
    exact Submodule.subset_span ⟨_, rfl⟩
  exact hl hx

/-- The real span of full roots is stable under the full Weyl group. -/
theorem weyl_weight_in_rootSpan (g : (R).weylGroup) (x : W)
    (hx : x ∈ (R).rootSpan ℝ) : g • x ∈ (R).rootSpan ℝ := by
  let l := (g.val.weightEquiv (R) (R)).toLinearMap.restrictScalars ℝ
  have hl : (R).rootSpan ℝ ≤ ((R).rootSpan ℝ).comap l := by
    rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    change g • (R).root α ∈ (R).rootSpan ℝ
    rw [(R).weylGroup_apply_root]
    exact Submodule.subset_span ⟨_, rfl⟩
  exact hl hx

/-- Weights in the real span of full roots have real coroot evaluations. -/
theorem rootSpan_coroot_real {x : W} (hx : x ∈ (R).rootSpan ℝ) (α : Φ) :
    (x ((R).coroot α)).im = 0 := by
  refine Submodule.span_induction (p := fun w _ ↦ (w ((R).coroot α)).im = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨β, rfl⟩
    change ((R).pairing β α).im = 0
    rw [← (R).algebraMap_pairingIn ℤ]
    simp
  · simp
  · intro x y _ _ hx hy
    simp only [LinearMap.add_apply, Complex.add_im, hx, hy, add_zero]
  · intro c y _ hy
    change (((c : ℂ) * y ((R).coroot α))).im = 0
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hy, mul_zero, zero_mul, add_zero]

/-- The compact restriction of any weight in the real root span is real. -/
theorem rootSpan_restrict_real {x : W} (hx : x ∈ (R).rootSpan ℝ) :
    C.IsRealWeight (x.comp i) := by
  intro H Y hY
  refine Submodule.span_induction (p := fun w _ ↦ ((w.comp i) H).im = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨α, rfl⟩
    exact C.isRealWeight_root α H Y hY
  · simp
  · intro x y _ _ hx hy
    change (x (i H) + y (i H)).im = 0
    exact (Complex.add_im _ _).trans (by rw [show (x (i H)).im = 0 from hx,
      show (y (i H)).im = 0 from hy, add_zero])
  · intro c y _ hy
    change (((c : ℂ) * y (i H))).im = 0
    simp [Complex.mul_im, show (y (i H)).im = 0 from hy]

/-- The average of the full invariant form and its pullback by the Cartan
involution. -/
def thetaAveragedCartanForm : LinearMap.BilinForm ℂ W :=
  (1 / 2 : ℂ) •
    (C.form.form + C.form.form.comp ((σ).weightEquiv (R) (R)).toLinearMap
      ((σ).weightEquiv (R) (R)).toLinearMap)

/-- Evaluation of the averaged form by the original full form. -/
theorem thetaAveragedCartanForm_apply (x y : W) :
    C.thetaAveragedCartanForm x y =
      (1 / 2 : ℂ) * (C.form.form x y + C.form.form ((σ) • x) ((σ) • y)) := rfl

set_option maxHeartbeats 850000 in
theorem thetaAveragedCartanForm_weyl (g : (R).weylGroup) (x y : W) :
    C.thetaAveragedCartanForm (g • x) (g • y) = C.thetaAveragedCartanForm x y := by
  let gθ : (R).weylGroup := ⟨(σ) * g.val * (σ)⁻¹, C.theta_conj_mem_weyl g⟩
  have he (v : W) : gθ • ((σ) • v) = (σ) • (g • v) := by
    change ((σ) * g.val * (σ)⁻¹) • ((σ) • v) = (σ) • (g.val • v)
    rw [mul_smul, mul_smul, inv_smul_smul]
  rw [C.thetaAveragedCartanForm_apply, C.thetaAveragedCartanForm_apply,
    C.form.apply_weylGroup_smul, ← he x, ← he y, C.form.apply_weylGroup_smul]

/-- With one fixed argument, the averaged form restricts to the compact weight form. -/
theorem thetaAveragedCartanForm_re_eq_compact_of_real {x y : W}
    (hx : C.IsRealWeight (x.comp i)) (hy : C.IsRealWeight (y.comp i))
    (hyθ : (σ) • y = y) :
    (C.thetaAveragedCartanForm x y).re = D.weightForm (x.comp i) (y.comp i) := by
  rw [C.form_agrees _ _ hx hy,
    C.theta_fixed_weight_extension hyθ, C.compact_project_weight_eq_mean,
    C.thetaAveragedCartanForm_apply, hyθ,
    map_smul C.form.form (1 / 2 : ℂ) (x + (σ) • x), LinearMap.smul_apply,
    map_add C.form.form x ((σ) • x), LinearMap.add_apply, smul_eq_mul]

theorem thetaAveragedCartanForm_re_eq_compact {x y : W} (hx : x ∈ (R).rootSpan ℝ)
    (hy : y ∈ (R).rootSpan ℝ) (hyθ : (σ) • y = y) :
    (C.thetaAveragedCartanForm x y).re = D.weightForm (x.comp i) (y.comp i) :=
  C.thetaAveragedCartanForm_re_eq_compact_of_real (C.rootSpan_restrict_real hx)
    (C.rootSpan_restrict_real hy) hyθ

/-- The quarter-sum of all full roots with the specified real coefficients.
The coefficients \(+1\) on positive roots and \(-1\) on negative roots give
the positive half-sum. -/
def signedFullRootWeight (ε : Φ → ℝ) : W :=
  (1 / 4 : ℂ) • ∑ α : Φ, (ε α : ℂ) • (R).root α

/-- A signed sum of full roots belongs to their real span. -/
theorem signedFullRootWeight_mem_rootSpan (ε : Φ → ℝ) :
    signedFullRootWeight (Q := Q) ε ∈ (R).rootSpan ℝ := by
  unfold signedFullRootWeight
  rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
  change (1 / 4 : ℝ) • (∑ α : Φ, ε α • (R).root α) ∈ (R).rootSpan ℝ
  exact (R).rootSpan ℝ |>.smul_mem _ (Submodule.sum_mem _ fun α _ ↦
    ((R).rootSpan ℝ).smul_mem _ (Submodule.subset_span ⟨α, rfl⟩))

/-- A Weyl element permutes the coefficients of a signed sum of full roots. -/
theorem signedFullRootWeight_weyl (ε : Φ → ℝ) (g : (R).weylGroup) :
    g • signedFullRootWeight (Q := Q) ε =
      signedFullRootWeight (Q := Q) (fun α ↦ ε (((R).weylGroupToPerm g).symm α)) := by
  let f := g.val.weightEquiv (R) (R)
  let e := (R).weylGroupToPerm g
  change f (signedFullRootWeight (Q := Q) ε) = _
  unfold signedFullRootWeight
  rw [map_smul, map_sum]
  have hr (α : Φ) : f ((R).root α) = (R).root (e α) := (R).weylGroup_apply_root g α
  simp only [map_smul, hr]
  congr 1
  exact Fintype.sum_equiv e _ _ fun α ↦ by rw [e.symm_apply_apply]

/-- Pairing a signed root sum with a full weight gives the corresponding sum of pairings. -/
theorem thetaAveragedCartanForm_signed (ε : Φ → ℝ) (x : W) :
    (C.thetaAveragedCartanForm (signedFullRootWeight (Q := Q) ε) x).re =
      (1 / 4 : ℝ) * ∑ α : Φ, ε α * (C.thetaAveragedCartanForm ((R).root α) x).re := by
  unfold signedFullRootWeight
  rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, LinearMap.sum_apply,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

/-- With a test weight that pairs nonnegatively with the positive roots, the
positive half-sum maximizes pairing among signed root sums. -/
theorem thetaAveragedCartanForm_signed_le (ε : Φ → ℝ) (hε : ∀ α, |ε α| ≤ 1) (v : W)
    (hv : ∀ α : Φ, Q.C.rootBase.IsPos α → 0 ≤ (C.thetaAveragedCartanForm ((R).root α) v).re) :
    (C.thetaAveragedCartanForm (signedFullRootWeight (Q := Q) ε) v).re ≤
      (C.thetaAveragedCartanForm
        (signedFullRootWeight (Q := Q) (fun α ↦ if Q.C.rootBase.IsPos α then 1 else -1)) v).re := by
  rw [C.thetaAveragedCartanForm_signed, C.thetaAveragedCartanForm_signed]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun α _ ↦ ?_
  have he := abs_le.mp (hε α)
  by_cases hα : Q.C.rootBase.IsPos α
  · rw [if_pos hα]
    exact mul_le_mul_of_nonneg_right he.2 (hv α hα)
  · rw [if_neg hα]
    let _ := (R).indexNeg
    have hneg : (R).root (-α) = -(R).root α := (R).root_eq_neg_iff.mpr rfl
    have hn := hv (-α) ((RootPairing.Base.IsPos.neg_iff_not Q.C.rootBase α).mpr hα)
    rw [hneg, map_neg, LinearMap.neg_apply, Complex.neg_re, neg_nonneg] at hn
    exact mul_le_mul_of_nonpos_right he.1 hn

set_option maxHeartbeats 1500000 in
/-- The squared compact norm of a signed full-root sum is bounded by
the squared compact norm of the positive half-sum. -/
theorem signedFullRootWeight_compact_norm_le (ε : Φ → ℝ) (hε : ∀ α, |ε α| ≤ 1) :
    let z := (signedFullRootWeight (Q := Q) ε).comp i
    let r := (signedFullRootWeight (Q := Q) (fun α ↦ if Q.C.rootBase.IsPos α then 1 else -1)).comp i
    D.weightForm z z ≤ D.weightForm r r := by
  classical
  let z := signedFullRootWeight (Q := Q) ε
  let r := signedFullRootWeight (Q := Q) (fun α ↦ if Q.C.rootBase.IsPos α then 1 else -1)
  let t := (z.comp i).comp proj
  have hz := signedFullRootWeight_mem_rootSpan (Q := Q) ε
  have hr : r ∈ (R).rootSpan ℝ := signedFullRootWeight_mem_rootSpan (Q := Q) _
  have ht : t ∈ (R).rootSpan ℝ := by
    change (z.comp i).comp proj ∈ (R).rootSpan ℝ
    rw [C.compact_project_weight_eq_mean,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
    change (1 / 2 : ℝ) • (z + (σ) • z) ∈ (R).rootSpan ℝ
    exact ((R).rootSpan ℝ).smul_mem _ (((R).rootSpan ℝ).add_mem hz (C.theta_weight_in_rootSpan z hz))
  have htθ : (σ) • t = t := by
    change (σ) • ((z.comp i).comp proj) = (z.comp i).comp proj
    rw [C.compact_project_weight_eq_mean]
    change ((σ).weightEquiv (R) (R)) ((1 / 2 : ℂ) • (z + (σ) • z)) =
      (1 / 2 : ℂ) • (z + (σ) • z)
    rw [map_smul, map_add]
    change (1 / 2 : ℂ) • ((σ) • z + (σ) • ((σ) • z)) = (1 / 2 : ℂ) • (z + (σ) • z)
    rw [C.theta_smul_theta_smul, add_comm z]
  obtain ⟨g, hvθ, hdom⟩ := C.exists_theta_fixed_dominant_translate t htθ (rootSpan_coroot_real (Q := Q) ht)
  let v := g • t
  have hv : v ∈ (R).rootSpan ℝ := weyl_weight_in_rootSpan (Q := Q) g t ht
  have hterm (α : Φ) (hα : Q.C.rootBase.IsPos α) :
      0 ≤ (C.thetaAveragedCartanForm ((R).root α) v).re := by
    have ha : (R).root α ∈ (R).rootSpan ℝ := Submodule.subset_span ⟨_, rfl⟩
    rw [C.thetaAveragedCartanForm_re_eq_compact ha hv hvθ, D.symmetric.eq]
    change 0 ≤ D.weightForm (v.comp i) (C.root α)
    rw [C.weightForm_root_eq_coroot _ (C.rootSpan_restrict_real hv) _ (by
      rw [C.theta_fixed_weight_extension hvθ]
      exact rootSpan_coroot_real (Q := Q) hv α), C.theta_fixed_weight_extension hvθ]
    exact mul_nonneg (C.restrictedRootCorootScale_pos α).le
      (pairing_nonneg_of_positive (R) Q.C.rootBase hdom hα)
  have hsum : (C.thetaAveragedCartanForm z t).re ≤ (C.thetaAveragedCartanForm r v).re := by
    rw [← C.thetaAveragedCartanForm_weyl g z t]
    change (C.thetaAveragedCartanForm (g • signedFullRootWeight (Q := Q) ε) v).re ≤ _
    rw [signedFullRootWeight_weyl]
    exact C.thetaAveragedCartanForm_signed_le _ (fun α ↦ hε _) v hterm
  let zc := z.comp i
  let rc := r.comp i
  let vc := v.comp i
  have htc : t.comp i = zc := by
    apply LinearMap.ext
    intro H
    exact congrArg zc (C.projectCompact_include H)
  have hnv : D.weightForm vc vc = D.weightForm zc zc := by
    change D.weightForm (v.comp i) (v.comp i) = D.weightForm zc zc
    rw [← C.thetaAveragedCartanForm_re_eq_compact hv hv hvθ]
    change (C.thetaAveragedCartanForm (g • t) (g • t)).re = _
    rw [C.thetaAveragedCartanForm_weyl, C.thetaAveragedCartanForm_re_eq_compact ht ht htθ, htc]
  rw [C.thetaAveragedCartanForm_re_eq_compact hz ht htθ,
    C.thetaAveragedCartanForm_re_eq_compact hr hv hvθ, htc] at hsum
  change D.weightForm zc zc ≤ D.weightForm rc rc
  have hpos : 0 ≤ D.weightForm (rc - vc) (rc - vc) := by
    by_cases h : rc - vc = 0
    · simp only [h, map_zero, le_refl]
    · exact (D.positive _ h).le
  simp only [map_sub, LinearMap.sub_apply] at hpos
  rw [show D.weightForm vc rc = D.weightForm rc vc from D.symmetric.eq _ _] at hpos
  exact by linarith only [hsum, hnv, hpos]


/-- The signed quarter-sum equals the positive half-sum for any full root base. -/
theorem signedFullRootWeight_eq_halfSum_of_base (b : (R).Base) :
    signedFullRootWeight (Q := Q) (fun α ↦ if b.IsPos α then 1 else -1) =
      (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter b.IsPos, (R).root α := by
  let sign (α : Φ) : ℝ := if b.IsPos α then 1 else -1
  let _ := (R).indexNeg
  let e : Equiv.Perm Φ := Function.Involutive.toPerm (fun α ↦ -α) neg_neg
  let u (α : Φ) : W := if b.IsPos α then (R).root α else 0
  let v (α : Φ) : W := if b.IsPos α then 0 else (R).root α
  have hv (α : Φ) : v (e α) = -u α := by
    have he : e α = -α := rfl
    have hr : (R).root (-α) = -(R).root α := (R).root_eq_neg_iff.mpr rfl
    by_cases hα : b.IsPos α
    · have hneg : ¬ b.IsPos (-α) := fun h ↦
        (RootPairing.Base.IsPos.neg_iff_not b α).mp h hα
      simp only [v, u, he, if_pos hα, if_neg hneg, hr]
    · have hneg := (RootPairing.Base.IsPos.neg_iff_not b α).mpr hα
      simp only [v, u, he, if_neg hα, if_pos hneg, neg_zero]
  have hs : (∑ α : Φ, v α) = -∑ α : Φ, u α := by
    rw [← Fintype.sum_equiv e (fun α ↦ v (e α)) v (fun _ ↦ rfl)]
    simp only [hv, Finset.sum_neg_distrib]
  have hz (α : Φ) :
      (sign α : ℂ) • (R).root α = u α - v α := by
    by_cases hα : b.IsPos α <;> simp [sign, u, v, hα]
  have hsum : (∑ α : Φ, (sign α : ℂ) • (R).root α) =
      ∑ α : Φ, (u α - v α) := Finset.sum_congr rfl (fun α _ ↦ hz α)
  change (1 / 4 : ℂ) • (∑ α : Φ, (sign α : ℂ) • (R).root α) = _
  rw [hsum, Finset.sum_sub_distrib, hs, sub_neg_eq_add, Finset.sum_filter]
  change _ = (1 / 2 : ℂ) • ∑ α : Φ, u α
  module

/-- Taking the signs of the fixed positive system yields its positive half-sum. -/
theorem signedFullRootWeight_positive_eq_rho :
    signedFullRootWeight (Q := Q) (fun α ↦ if Q.C.rootBase.IsPos α then 1 else -1) = Q.C.rho := by
  rw [signedFullRootWeight_eq_halfSum_of_base, PositiveCartan.rho]
  rw [show Finset.univ.filter (fun α : Φ ↦ 0 < (α.1 Q.C.positiveElement).re) =
      Finset.univ.filter Q.C.rootBase.IsPos from
    Finset.filter_congr (fun α _ ↦ (Q.C.rootBase_isPos_iff α).symm)]

/-- The positive half-sum on the compact Cartan is the restriction of the
full positive half-sum. -/
theorem rho_comp_includeCompact :
    Q.C.rho.comp i = C.rho (fun _ ↦ True) := by
  apply LinearMap.ext
  intro H
  simp only [PositiveCartan.rho, BottomLayerCartan.rho, BottomLayerCartan.root, true_and,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, Q.C.rootBase_isPos_iff]


set_option maxHeartbeats 850000 in
/-- The positive half-sum minus any set of distinct positive roots is a
signed root sum whose coefficients have absolute value at most one. -/
theorem exists_signedFullRootWeight_eq_rho_sub_positiveRootSum (S : Finset Φ)
    (hS : ∀ α ∈ S, Q.C.rootBase.IsPos α) :
    ∃ ε : Φ → ℝ, (∀ α, |ε α| ≤ 1) ∧
      signedFullRootWeight (Q := Q) ε = Q.C.rho - ∑ α ∈ S, (R).root α := by
  classical
  let _ := (R).indexNeg
  let posSign (α : Φ) : ℝ := if Q.C.rootBase.IsPos α then 1 else -1
  let mark (α : Φ) : ℝ := if α ∈ S then 1 else 0
  let eps (α : Φ) : ℝ := posSign α - 2 * (mark α - mark (-α))
  have heps (α : Φ) : |eps α| ≤ 1 := by
    by_cases hα : Q.C.rootBase.IsPos α
    · have hn : -α ∉ S := fun hn ↦
        (RootPairing.Base.IsPos.neg_iff_not Q.C.rootBase α).mp (hS (-α) hn) hα
      by_cases h : α ∈ S <;> simp only [eps, posSign, mark, hα, h, hn, if_true, if_false] <;> norm_num
    · have hn : α ∉ S := fun h ↦ hα (hS α h)
      by_cases h : -α ∈ S <;> simp only [eps, posSign, mark, hα, h, hn, if_true, if_false] <;> norm_num
  let e : Equiv.Perm Φ := Function.Involutive.toPerm (fun α ↦ -α) neg_neg
  have hmark : (∑ α : Φ, (mark α : ℂ) • (R).root α) = ∑ α ∈ S, (R).root α := by
    simp only [mark, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
      ite_smul, one_smul, zero_smul]
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun α : Φ ↦ α ∈ S) = S := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hf]
  have hop : (∑ α : Φ, (mark (-α) : ℂ) • (R).root α) = -∑ α ∈ S, (R).root α := by
    let f (α : Φ) := (mark (-α) : ℂ) • (R).root α
    have he (α : Φ) : f (e α) = -((mark α : ℂ) • (R).root α) := by
      change (mark (- -α) : ℂ) • (R).root (-α) = _
      rw [neg_neg, show (R).root (-α) = -(R).root α from (R).root_eq_neg_iff.mpr rfl, smul_neg]
    change (∑ α : Φ, f α) = _
    rw [← Fintype.sum_equiv e (fun α ↦ f (e α)) f (fun _ ↦ rfl)]
    simp only [he, Finset.sum_neg_distrib, hmark]
  have hρ : signedFullRootWeight (Q := Q) posSign = Q.C.rho :=
    signedFullRootWeight_positive_eq_rho (Q := Q)
  have hdecomp : signedFullRootWeight (Q := Q) eps = Q.C.rho - ∑ α ∈ S, (R).root α := by
    rw [← hρ]
    unfold signedFullRootWeight eps
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_smul, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hmark, hop]
    module
  exact ⟨eps, heps, hdecomp⟩

/-- Subtracting any sum of distinct positive full roots from the positive
half-sum cannot increase its squared norm on the compact Cartan. -/
theorem rho_sub_positiveRootSum_compact_norm_le (S : Finset Φ)
    (hS : ∀ α ∈ S, Q.C.rootBase.IsPos α) :
    let r := Q.C.rho.comp i
    let z := (Q.C.rho - ∑ α ∈ S, (R).root α).comp i
    D.weightForm z z ≤ D.weightForm r r := by
  obtain ⟨ε, hε, he⟩ := exists_signedFullRootWeight_eq_rho_sub_positiveRootSum (Q := Q) S hS
  simpa only [he, signedFullRootWeight_positive_eq_rho] using
    C.signedFullRootWeight_compact_norm_le ε hε

end ClassicalFPP.BottomLayerCartan

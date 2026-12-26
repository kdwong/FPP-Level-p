import ClassicalFPP.RestrictedSignedRootNorm

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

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
local notation "i" => C.includeCompact
local notation "pair" => D.weightForm

theorem activeRoot_grading_eq_zero (lambdaA : C.Weight)
    (hcontains : C.ContainsLambdaAParabolic lambdaA) (α : Φ)
    (ha : pair lambdaA (C.root α) = 0) : α.1 Q.grading = 0 := by
  let β := (R).reflectionPerm α α
  have hneg : (R).root β = -(R).root α := (R).root_eq_neg_iff.mpr rfl
  have hroot : C.root β = -C.root α := by
    apply LinearMap.ext
    intro T
    exact congrArg (fun z : W ↦ z (i T)) hneg
  have hβ := hcontains β (by rw [hroot, map_neg, ha, neg_zero])
  have he : β.1 Q.grading = -(α.1 Q.grading) :=
    congrArg (fun z : W ↦ z Q.grading) hneg
  rw [he, Complex.neg_re] at hβ
  exact Complex.ext (le_antisymm (neg_nonneg.mp hβ) (hcontains α ha.ge)) (Q.grading_real α)

/-- Under the parabolic containment hypothesis, a root of positive parabolic
 degree belongs to the ambient positive system. -/
theorem isPos_of_positive_grading (lambdaA : C.Weight)
    (hdom : C.Dominant (fun _ ↦ True) lambdaA)
    (hcontains : C.ContainsLambdaAParabolic lambdaA) (α : Φ) (ha : 0 < (α.1 Q.grading).re) :
    Q.C.rootBase.IsPos α := by
  by_contra hn
  let β := (R).reflectionPerm α α
  have hpβ : Q.C.rootBase.IsPos β := (RootPairing.Base.IsPos.neg_iff_not Q.C.rootBase α).mpr hn
  have hneg : (R).root β = -(R).root α := (R).root_eq_neg_iff.mpr rfl
  have he : β.1 Q.grading = -(α.1 Q.grading) :=
    congrArg (fun z : W ↦ z Q.grading) hneg
  have hb := hcontains β (hdom.2 β trivial hpβ)
  rw [he, Complex.neg_re] at hb
  exact ha.not_ge (neg_nonneg.mp hb)

/-- The projected parameter pairs strictly positively with every root of
the parabolic nilradical. -/
theorem weightForm_lambdaA_pos_of_positive_grading (lambdaA : C.Weight)
    (hdom : C.Dominant (fun _ ↦ True) lambdaA)
    (hcontains : C.ContainsLambdaAParabolic lambdaA) (α : Φ) (ha : 0 < (α.1 Q.grading).re) :
    0 < pair lambdaA (C.root α) := by
  have hp := C.isPos_of_positive_grading lambdaA hdom hcontains α ha
  refine lt_of_le_of_ne (hdom.2 α trivial hp) (fun he ↦ ?_)
  have hzero := C.activeRoot_grading_eq_zero lambdaA hcontains α he.symm
  rw [hzero, Complex.zero_re] at ha
  exact (lt_irrefl _ ha)

set_option maxHeartbeats 1600000 in
/-- Reflections in the active chamber walls give a Weyl translate
antidominant at every active positive root. The translate preserves the
parabolic grading and decreases pairing with any dominant compact weight. -/
theorem exists_activeWeyl_antidominant (lambdaA v : C.Weight)
    (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (hv : C.Dominant (fun _ ↦ True) v) (x : W) (hx : x ∈ (R).rootSpan ℝ) :
    ∃ g : (R).weylGroup,
      (∀ β : Φ, ((R).weylGroupToPerm g β).1 Q.grading = β.1 Q.grading) ∧
      pair v ((g • x).comp i) ≤ pair v (x.comp i) ∧
      ∀ α : Φ, Q.C.rootBase.IsPos α → pair lambdaA (C.root α) = 0 →
        ((g • x) ((R).coroot α)).re ≤ 0 := by
  classical
  let _ : Finite (R).weylGroup := RootPairing.finite_weylGroup (R)
  let _ : Fintype (R).weylGroup := Fintype.ofFinite _
  let cost (g : (R).weylGroup) := pair v ((g • x).comp i)
  let admissible (g : (R).weylGroup) :=
    (∀ β : Φ, ((R).weylGroupToPerm g β).1 Q.grading = β.1 Q.grading) ∧
      cost g ≤ pair v (x.comp i)
  let q (g : (R).weylGroup) := ((g • x) (i C.positiveElement)).re
  let A := Finset.univ.filter admissible
  have h1 : (1 : (R).weylGroup) ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simp [admissible, cost]⟩
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image A q ⟨1, h1⟩
  have hg' : admissible g := (Finset.mem_filter.mp hg).2
  refine ⟨g, hg'.1, hg'.2, fun α hα ha ↦ ?_⟩
  by_contra! hc
  let s := RootPairing.weylGroup.ofIdx (R) α
  let c := ((g • x) ((R).coroot α)).re
  have hcreal : ((g • x) ((R).coroot α)).im = 0 :=
    rootSpan_coroot_real (Q := Q) (weyl_weight_in_rootSpan (Q := Q) g x hx) α
  have hcast : (g • x) ((R).coroot α) = (c : ℂ) :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using hcreal)
  have hstep : (s * g) • x = g • x - (c : ℂ) • (R).root α := by
    rw [mul_smul, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      RootPairing.reflection_apply]
    change g • x - (g • x) ((R).coroot α) • (R).root α = _
    rw [hcast]
  have hcost : cost (s * g) = cost g - c * pair v (C.root α) := by
    change pair v (((s * g) • x).comp i) = _
    rw [hstep]
    change pair v ((g • x).comp i - c • C.root α) = _
    simp only [cost, map_sub, map_smul, smul_eq_mul]
  have hgrade := C.activeRoot_grading_eq_zero lambdaA hcontains α ha
  have hsg : s * g ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro β
      rw [map_mul, Equiv.Perm.mul_apply]
      change (R).root ((R).reflectionPerm α ((R).weylGroupToPerm g β)) Q.grading = β.1 Q.grading
      rw [(R).root_reflectionPerm, RootPairing.reflection_apply, LinearMap.sub_apply,
        LinearMap.smul_apply]
      change (R).root ((R).weylGroupToPerm g β) Q.grading - _ • α.1 Q.grading = β.1 Q.grading
      rw [hgrade, smul_zero, sub_zero]
      exact hg'.1 β
    · rw [hcost]
      exact (sub_le_self _ (mul_nonneg hc.le (hv.2 α trivial hα))).trans hg'.2
  have hq : q (s * g) = q g - c * ((R).root α (i C.positiveElement)).re := by
    change (((s * g) • x) (i C.positiveElement)).re = _
    rw [hstep, LinearMap.sub_apply, Complex.sub_re, LinearMap.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hqα := (C.positive_full α (C.root_restrict_ne_zero α)).mp hα
  exact (not_le_of_gt (by rw [hq]; exact sub_lt_self _ (mul_pos hc hqα))) (hmin (s * g) hsg)

end ClassicalFPP.BottomLayerCartan


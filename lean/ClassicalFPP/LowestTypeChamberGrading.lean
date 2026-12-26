import ClassicalFPP.LeviChamberProjection
import ClassicalFPP.CompactReferenceForms
import ClassicalFPP.CompactChamberHalfSum
import ClassicalFPP.CompactRootPairingSign
import Mathlib.LinearAlgebra.BilinearForm.Properties

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- The real vector space of weights real on the imaginary compact Cartan. -/
def realWeightSpace : Submodule ℝ C.Weight where
  carrier := {ν | C.IsRealWeight ν}
  zero_mem' := by intro H Y hY; simp
  add_mem' := by
    intro μ ν hμ hν H Y hY
    simp only [LinearMap.add_apply, Complex.add_im, hμ H Y hY, hν H Y hY, add_zero]
  smul_mem' := by
    intro r μ hμ H Y hY
    change (((r : ℂ) * μ H).im) = 0
    simp [Complex.mul_im, hμ H Y hY]

/-- The restricted half-sum is real on the imaginary compact-real Cartan. -/
theorem isRealWeight_chamberRho : C.IsRealWeight (C.rho (fun _ ↦ True)) := by
  classical
  change C.rho (fun _ ↦ True) ∈ C.realWeightSpace
  unfold rho
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf]
  exact C.realWeightSpace.smul_mem (1 / 2 : ℝ)
    (C.realWeightSpace.sum_mem fun α _ ↦ C.isRealWeight_root α)

private theorem eq_zero_of_isRealWeight_and_I_smul (x : C.Weight)
    (hx : C.IsRealWeight x) (hIx : C.IsRealWeight (Complex.I • x)) : x = 0 := by
  by_contra hn
  have hp := D.positive x hn
  have hi := D.positive (Complex.I • x) (smul_ne_zero Complex.I_ne_zero hn)
  rw [C.form_agrees x x hx hx] at hp
  rw [C.form_agrees (Complex.I • x) (Complex.I • x) hIx hIx] at hi
  let y : Module.Dual ℂ Q.C.h := x.comp C.projectCompact
  change 0 < (C.form.form y y).re at hp
  change 0 < (C.form.form (Complex.I • y) (Complex.I • y)).re at hi
  rw [C.form.form.map_smul Complex.I y, LinearMap.smul_apply,
    (C.form.form y).map_smul Complex.I y, smul_smul, Complex.I_mul_I,
    neg_one_smul, Complex.neg_re] at hi
  linarith


/-- The real compact weights are spanned over \(\mathbb R\) by the
restrictions of the full roots. -/
theorem realWeight_mem_span_restricted_roots (μ : C.Weight) (hμ : C.IsRealWeight μ) :
    μ ∈ Submodule.span ℝ (Set.range C.root) := by
  let W := Module.Dual ℂ Q.C.h
  let R := Q.C.rootSystem
  let S := Submodule.span ℝ (Set.range C.root)
  have hS : S ≤ C.realWeightSpace :=
    Submodule.span_le.mpr (by rintro _ ⟨α, rfl⟩; exact C.isRealWeight_root α)
  let f : W →ₗ[ℂ] C.Weight := LinearMap.lcomp ℂ ℂ C.includeCompact
  have hf : Function.Surjective f := fun ν ↦ ⟨ν.comp C.projectCompact,
    LinearMap.ext fun H ↦ congrArg ν (C.projectCompact_include H)⟩
  have hspan : Submodule.span ℂ (Set.range C.root) = ⊤ := by
    have hfroot : Set.range C.root = f '' Set.range R.root := by
      rw [← Set.range_comp]
      rfl
    rw [hfroot, ← Submodule.map_span, RootPairing.IsRootSystem.span_root_eq_top,
      Submodule.map_top, LinearMap.range_eq_top.mpr hf]
  have hm : μ ∈ Submodule.span ℂ (Set.range C.root) := by rw [hspan]; exact Submodule.mem_top
  have hsplit (x : C.Weight) (hx : x ∈ Submodule.span ℂ (Set.range C.root)) :
      ∃ v w : C.Weight, v ∈ S ∧ w ∈ S ∧ x = v + Complex.I • w := by
    induction hx using Submodule.span_induction with
    | mem ν hν =>
      exact ⟨ν, 0, Submodule.subset_span hν, S.zero_mem, by simp⟩
    | zero => exact ⟨0, 0, S.zero_mem, S.zero_mem, by simp⟩
    | add ν ν' _ _ ih ih' =>
      obtain ⟨v, w, hv, hw, rfl⟩ := ih
      obtain ⟨v', w', hv', hw', rfl⟩ := ih'
      exact ⟨v + v', w + w', S.add_mem hv hv', S.add_mem hw hw', by rw [smul_add]; abel⟩
    | smul z ν _ ih =>
      obtain ⟨v, w, hv, hw, rfl⟩ := ih
      refine ⟨z.re • v - z.im • w, z.im • v + z.re • w,
        S.sub_mem (S.smul_mem _ hv) (S.smul_mem _ hw),
        S.add_mem (S.smul_mem _ hv) (S.smul_mem _ hw), ?_⟩
      change z • (v + Complex.I • w) =
        (z.re : ℂ) • v - (z.im : ℂ) • w +
          Complex.I • ((z.im : ℂ) • v + (z.re : ℂ) • w)
      calc
        _ = ((z.re : ℂ) + z.im * Complex.I) • (v + Complex.I • w) :=
          congrArg (fun a : ℂ ↦ a • (v + Complex.I • w)) (Complex.re_add_im z).symm
        _ = _ := by
          simp only [add_smul, smul_add, smul_smul, add_mul]
          rw [show (z.im : ℂ) * Complex.I * Complex.I = -(z.im : ℂ) by
            rw [mul_assoc, Complex.I_mul_I, mul_neg_one]]
          rw [mul_comm Complex.I (z.im : ℂ), mul_comm Complex.I (z.re : ℂ)]
          simp only [neg_smul, sub_eq_add_neg]
          abel
  obtain ⟨v, w, hv, hw, he⟩ := hsplit μ hm
  have hv' : C.IsRealWeight v := hS hv
  have hw' : C.IsRealWeight w := hS hw
  have hi' : C.IsRealWeight (Complex.I • w) := by
    intro H Y hY
    have hf := hμ H Y hY
    rw [he, LinearMap.add_apply, Complex.add_im, hv' H Y hY, zero_add] at hf
    exact hf
  have hz : w = 0 := C.eq_zero_of_isRealWeight_and_I_smul w hw' hi'
  rw [he, hz, smul_zero, add_zero]
  exact hv

/-- A real compact weight, extended to the full Cartan by the compact
projection, takes real values on the full coroots. -/
theorem realWeight_extension_coroot_real (μ : C.Weight) (hμ : C.IsRealWeight μ)
    (α : Q.C.h.root) :
    ((μ.comp C.projectCompact) (Q.C.rootSystem.coroot α)).im = 0 := by
  have hall (x : C.Weight) (hx : x ∈ Submodule.span ℝ (Set.range C.root)) :
      ((x.comp C.projectCompact) (Q.C.rootSystem.coroot α)).im = 0 := by
    induction hx using Submodule.span_induction with
    | mem ν hν =>
      obtain ⟨β, rfl⟩ := hν
      exact C.root_comp_projectCompact_coroot_real β α
    | zero => simp
    | add ν ν' _ _ hν hν' =>
      let t := C.projectCompact (Q.C.rootSystem.coroot α)
      change (ν t).im = 0 at hν
      change (ν' t).im = 0 at hν'
      change (ν t + ν' t).im = 0
      rw [Complex.add_im, hν, hν', add_zero]
    | smul r ν _ hν =>
      let t := C.projectCompact (Q.C.rootSystem.coroot α)
      change (ν t).im = 0 at hν
      change (((r : ℂ) * ν t).im) = 0
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hν, mul_zero, zero_mul, add_zero]
  exact hall μ (C.realWeight_mem_span_restricted_roots μ hμ)

/-- Every real linear functional on the real compact weights is represented
by pairing with a real compact weight. -/
theorem exists_realWeight_representing (L : C.Weight →ₗ[ℝ] ℝ) :
    ∃ v : C.Weight, C.IsRealWeight v ∧
      ∀ x : C.Weight, C.IsRealWeight x → D.weightForm x v = L x := by
  letI : FiniteDimensional ℝ C.Weight := FiniteDimensional.trans ℝ ℂ C.Weight
  let W := C.realWeightSpace
  let b := D.weightForm.restrict W
  have hleft : ∀ x : W, (∀ y : W, b x y = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext
    by_contra hn
    exact (ne_of_gt (D.positive (x : C.Weight) hn)) (hx x)
  have hright : ∀ y : W, (∀ x : W, b x y = 0) → y = 0 := by
    intro y hy
    exact hleft y (fun x ↦ (D.symmetric.eq (y : C.Weight) (x : C.Weight)).trans (hy x))
  have hn : b.Nondegenerate := ⟨hleft, hright⟩
  let f := L.comp W.subtype
  let v : W := (b.toDual hn).symm f
  refine ⟨v.val, v.property, fun x hx ↦ ?_⟩
  rw [D.symmetric.eq x v]
  change (b.toDual hn v) ⟨x, hx⟩ = L x
  rw [(b.toDual hn).apply_symm_apply f]
  rfl

set_option maxHeartbeats 800000 in
/-- A real compact weight is represented by evaluation at an actual
imaginary element of the compact Cartan. -/
theorem exists_imaginaryCompactCartan_representing_weight
    (a : C.Weight) :
    ∃ H : D.h,
      (∃ Y : P.kReal, ((H : P.k) : ℂ ⊗[ℝ] g₀) = Complex.I ⊗ₜ[ℝ] (Y : g₀)) ∧
      ∀ x : C.Weight, C.IsRealWeight x → D.weightForm a x = (x H).re := by
  let 𝔤 := ℂ ⊗[ℝ] g₀
  let i : D.h →ₗ[ℝ] 𝔤 :=
    (P.k.incl.toLinearMap.comp D.h.incl.toLinearMap).restrictScalars ℝ
  let j : P.kReal →ₗ[ℝ] 𝔤 :=
    (TensorProduct.mk ℝ ℂ g₀ Complex.I).comp P.kReal.incl.toLinearMap
  let J := j.range.comap i
  let E := C.realWeightSpace
  letI : FiniteDimensional ℝ D.h := FiniteDimensional.trans ℝ ℂ D.h
  have hJ (H : D.h) (Y : P.kReal)
      (he : ((H : P.k) : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀)) : H ∈ J :=
    ⟨Y, he.symm⟩
  let e : E →ₗ[ℝ] Module.Dual ℝ J :=
    { toFun := fun x ↦
        { toFun := fun H ↦ ((x : C.Weight) (H : D.h)).re
          map_add' := fun H K ↦ by simp
          map_smul' := fun r H ↦ by simp }
      map_add' := fun x y ↦ LinearMap.ext fun H ↦ by
        change ((x : C.Weight) (H : D.h) + (y : C.Weight) (H : D.h)).re =
          ((x : C.Weight) (H : D.h)).re + ((y : C.Weight) (H : D.h)).re
        exact Complex.add_re _ _
      map_smul' := fun r x ↦ LinearMap.ext fun H ↦ by
        change ((r : ℂ) * (x : C.Weight) (H : D.h)).re =
          r * ((x : C.Weight) (H : D.h)).re
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
  have he : Function.Injective e := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    apply (Submodule.mem_bot ℝ).mpr
    by_contra hx₀
    have heval (H : D.h) (Y : P.kReal)
        (hH : ((H : P.k) : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀)) :
        ((x : C.Weight) H).re = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx) ⟨H, hJ H Y hH⟩
    have hIx : C.IsRealWeight (Complex.I • (x : C.Weight)) := by
      intro H Y hH
      rw [LinearMap.smul_apply, smul_eq_mul, Complex.mul_im]
      simp [heval H Y hH]
    exact hx₀ (Subtype.ext (C.eq_zero_of_isRealWeight_and_I_smul (x : C.Weight) x.property hIx))
  obtain ⟨ℓ, hℓ⟩ := LinearMap.dualMap_surjective_of_injective he
    ((D.weightForm a).comp E.subtype)
  let H := (Module.evalEquiv ℝ J).symm ℓ
  obtain ⟨Y, hY⟩ := H.property
  refine ⟨H.val, ⟨Y, hY.symm⟩, fun x hx ↦ ?_⟩
  have h := LinearMap.congr_fun hℓ (⟨x, hx⟩ : E)
  change ℓ (e ⟨x, hx⟩) = D.weightForm a x at h
  rw [← Module.apply_evalEquiv_symm_apply ℝ J (e ⟨x, hx⟩) ℓ] at h
  exact h.symm

/-- The grading associated to a real projected parameter evaluates a
full root by pairing its restriction with that parameter. -/
theorem exists_projectedParameter_grading (a : C.Weight) :
    ∃ H : D.h,
      (∃ Y : P.kReal, ((H : P.k) : ℂ ⊗[ℝ] g₀) = Complex.I ⊗ₜ[ℝ] (Y : g₀)) ∧
      ∀ α : Q.C.h.root,
        α.1 (C.includeCompact H) = (D.weightForm a (C.root α) : ℂ) := by
  obtain ⟨H, ⟨Y, hY⟩, hH⟩ := C.exists_imaginaryCompactCartan_representing_weight a
  refine ⟨H, ⟨Y, hY⟩, fun α ↦ ?_⟩
  apply Complex.ext
  · exact (hH (C.root α) (C.isRealWeight_root α)).symm
  · simpa only [root, LinearMap.comp_apply, LieAlgebra.IsKilling.rootSystem_root_apply,
        LieModule.Weight.toLinear_apply, Complex.ofReal_im] using C.isRealWeight_root α H Y hY

/-- A real linear functional that vanishes on the degree-zero roots takes
the same value on a real weight and its chamber projection, provided the
parabolic contains the parabolic defined by the projected weight. -/
theorem functional_eq_of_chamberProjection
    (ν lam : C.Weight) (hν : C.IsRealWeight ν)
    (h : C.IsProjection (fun _ ↦ True) ν lam) (hq : C.ContainsLambdaAParabolic lam)
    (L : C.Weight →ₗ[ℝ] ℝ) (hL : ∀ α, (α.1 Q.grading).re = 0 → L (C.root α) = 0) :
    L ν = L lam := by
  obtain ⟨v, hvreal, hv⟩ := C.exists_realWeight_representing L
  have hroot (α : Q.C.h.root) (hz : D.weightForm lam (C.root α) = 0) :
      (α.1 Q.grading).re = 0 := by
    let β := Q.C.rootSystem.reflectionPerm α α
    have hβ : Q.C.rootSystem.root β = -Q.C.rootSystem.root α :=
      (Q.C.rootSystem.root_eq_neg_iff).mpr rfl
    have hβ' : C.root β = -C.root α := by
      ext H
      exact congrArg (fun w : Module.Dual ℂ Q.C.h ↦ w (C.includeCompact H)) hβ
    have hβg : β.1 Q.grading = -α.1 Q.grading :=
      congrArg (fun w : Module.Dual ℂ Q.C.h ↦ w Q.grading) hβ
    have hp := hq α (by rw [hz])
    have hm := hq β (by rw [hβ', map_neg, hz, neg_zero])
    rw [hβg, Complex.neg_re] at hm
    exact le_antisymm (neg_nonneg.mp hm) hp
  have hv0 (α : Q.C.h.root) (hz : D.weightForm lam (C.root α) = 0) :
      D.weightForm (v : C.Weight) (C.root α) = 0 := by
    rw [D.symmetric.eq, hv _ (C.isRealWeight_root α), hL α (hroot α hz)]
  have hp := C.weightForm_residual_nonpos_of_active_walls ν lam v h hvreal
    (fun α _ hα ↦ (hv0 α hα).ge)
  have hm := C.weightForm_residual_nonpos_of_active_walls ν lam (-(v : C.Weight)) h
    (show C.IsRealWeight (-(v : C.Weight)) by
      intro T Y hY
      rw [LinearMap.neg_apply, Complex.neg_im, hvreal T Y hY, neg_zero])
    (fun α _ hα ↦ by rw [map_neg, LinearMap.neg_apply, hv0 α hα, neg_zero])
  have hreal : C.IsRealWeight (ν - lam) := by
    intro T Y hY
    rw [LinearMap.sub_apply, Complex.sub_im, hν T Y hY, h.1.1 T Y hY, sub_zero]
  rw [hv _ hreal, map_sub] at hp
  rw [map_neg, hv _ hreal, map_sub] at hm
  linarith

/-- The value on the parabolic grading is constant among compact highest
weights with the same ambient \(\lambda_a\) projection. -/
theorem grading_eq_of_same_lambdaA (μ η lam : C.Weight)
    (hμ : C.IsLambdaA μ lam) (hη : C.IsLambdaA η lam)
    (hq : C.ContainsLambdaAParabolic lam) :
    μ C.compactGrading = η C.compactGrading := by
  let L : C.Weight →ₗ[ℝ] ℝ :=
    Complex.reLm.comp ((LinearMap.applyₗ C.compactGrading).restrictScalars ℝ)
  have hL (α : Q.C.h.root) (hα : (α.1 Q.grading).re = 0) : L (C.root α) = 0 := by
    change ((Q.C.rootSystem.root α) (C.includeCompact C.compactGrading)).re = 0
    rwa [C.grading_eq]
  have hr (ξ : C.Weight) (hξ : C.IsLambdaA ξ lam) :
      C.IsRealWeight (ξ + 2 • D.rho - C.rho (fun _ ↦ True)) := by
    intro T Y hY
    rw [LinearMap.sub_apply, Complex.sub_im, hξ.1.1 T Y hY,
      C.isRealWeight_chamberRho T Y hY, sub_zero]
  have hμL := C.functional_eq_of_chamberProjection _ _ (hr μ hμ) hμ.2 hq L hL
  have hηL := C.functional_eq_of_chamberProjection _ _ (hr η hη) hη.2 hq L hL
  have hre : (μ C.compactGrading).re = (η C.compactGrading).re := by
    have heq := hμL.trans hηL.symm
    simp only [map_sub, map_add] at heq
    change L μ + L (2 • D.rho) - L (C.rho (fun _ ↦ True)) =
      L η + L (2 • D.rho) - L (C.rho (fun _ ↦ True)) at heq
    change L μ = L η
    linarith only [heq]
  obtain ⟨Y, hY⟩ := Q.imaginary_compact
  have ht : ((C.compactGrading : D.h) : P.k).val = Complex.I ⊗ₜ[ℝ] (Y : g₀) := by
    rw [← C.include_eq, C.grading_eq]
    exact hY
  exact Complex.ext hre
    (((C.isRealWeight_of_isLambdaA hμ) _ _ ht).trans
      ((C.isRealWeight_of_isLambdaA hη) _ _ ht).symm)

/-- The projection onto the ambient chamber of the determinant-shifted
compact parameter minus the ambient half-sum is obtained by translating
the Levi projection. -/
theorem isProjection_of_leviLambdaA_of_weightShift (ξ μ lam : C.Weight)
    (hξ : C.IsLeviLambdaA ξ (lam - Q.rhoU.comp C.includeCompact))
    (hshift : μ = ξ + C.noncompactShift)
    (hlam : C.Dominant (fun _ ↦ True) lam) (hq : C.ContainsLambdaAParabolic lam) :
    C.IsProjection (fun _ ↦ True) (μ + 2 • D.rho - C.rho (fun _ ↦ True)) lam := by
  refine ⟨hlam, ?_⟩
  intro η hη
  let ω := Q.rhoU.comp C.includeCompact
  let roots := fun α : Q.C.h.root ↦ (α.1 Q.grading).re = 0
  have hη' : C.Dominant roots (η - ω) := by
    refine ⟨?_, ?_⟩
    · intro T Y hY
      rw [LinearMap.sub_apply, Complex.sub_im, hη.1 T Y hY,
        C.isRealWeight_rhoU T Y hY, sub_zero]
    · intro α ha hp
      rw [map_sub, LinearMap.sub_apply, show D.weightForm ω (C.root α) = 0 from
        C.weightForm_rhoU_root_eq_zero α ha, sub_zero]
      exact hη.2 α trivial hp
  have hmin := hξ.2.2 (η - ω) hη'
  have hr : C.rho (fun _ ↦ True) = C.rho roots + ω := C.rho_eq_leviRho_add_rhoU hlam hq
  have hw : ξ + 2 • C.leviRhoCompact = μ + 2 • D.rho - 2 • ω :=
    C.shifted_compact_weight_eq μ ξ hshift
  have he (t : C.Weight) :
      ξ + 2 • C.leviRhoCompact - C.rho roots - (t - ω) =
        μ + 2 • D.rho - C.rho (fun _ ↦ True) - t := by
    rw [hw, hr, two_nsmul]
    abel
  change D.weightForm (ξ + 2 • C.leviRhoCompact - C.rho roots - (lam - ω))
      (ξ + 2 • C.leviRhoCompact - C.rho roots - (lam - ω)) ≤
    D.weightForm (ξ + 2 • C.leviRhoCompact - C.rho roots - (η - ω))
      (ξ + 2 • C.leviRhoCompact - C.rho roots - (η - ω)) at hmin
  exact (by simpa only [he] using hmin)

end ClassicalFPP.BottomLayerCartan

import ClassicalFPP.ChamberProjectionSupport
import ClassicalFPP.RightInductionLeviCenterRootWord
import ClassicalFPP.CompactReferenceForms

noncomputable section

open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "W" => Module.Dual ℂ Q.C.h
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "R" => Q.C.rootSystem
local notation "B₀" => D.weightForm
local notation "hC" => C.ambientPoints
local notation "K" => P.compactLiePair hC
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

/-- The linear functional represented by a real weight orthogonal to the
Levi roots is evaluation at a compact Cartan element central in the Levi. -/
theorem exists_leviCentralCartan_representing_weight (a : C.Weight)
    (ha : C.IsRealWeight a)
    (horth : ∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 → B₀ a (C.root α) = 0) :
    ∃ H : D.h, j (C.includeCompact H) ∈ Q.leviCenter ∧
      ∀ x : C.Weight, C.IsRealWeight x → B₀ a x = (x H).re := by
  let a₀ := a.comp C.projectCompact
  let H₀ := (Module.evalEquiv ℂ Q.C.h).symm (C.form.form a₀)
  let H := C.projectCompact H₀
  have hEval (x : W) : x H₀ = C.form.form a₀ x :=
    Module.apply_evalEquiv_symm_apply ℂ Q.C.h x _
  obtain ⟨haSpan, _⟩ := C.compactWeight_extension_real_and_fixed a ha
  have hzero (α : Q.C.h.root) (hα : (α.1 Q.grading).re = 0) :
      C.form.form a₀ ((R).root α) = 0 := by
    have hreal := rootSpan_coroot_real (Q := Q) haSpan α
    have he := C.weightForm_root_eq_coroot a ha α hreal
    have hre : (a₀ ((R).coroot α)).re = 0 := by
      have h := horth α hα
      rw [he] at h
      exact (mul_eq_zero.mp h).resolve_left (C.restrictedRootCorootScale_pos α).ne'
    have hval : a₀ ((R).coroot α) = 0 := Complex.ext hre hreal
    have h := C.two_mul_form_apply_root α a₀
    rw [hval, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hRoot (α : Q.C.h.root) (hα : (α.1 Q.grading).re = 0) :
      α.1 (C.includeCompact H) = 0 := by
    have hβ : ((C.thetaRootPerm α).1 Q.grading).re = 0 := by
      rw [C.thetaRootPerm_grade, hα]
    have h := LinearMap.congr_fun (C.root_comp_projectCompact α) H₀
    change α.1 (C.includeCompact H) = (1 / 2 : ℂ) *
      ((R).root α H₀ + (R).root (C.thetaRootPerm α) H₀) at h
    rw [hEval, hEval, hzero α hα, hzero _ hβ, add_zero, mul_zero] at h
    exact h
  refine ⟨H, ?_, fun x hx ↦ ?_⟩
  · let E := LieAlgebra.ad ℂ 𝔤 (C.includeCompact H : 𝔤)
    have hle : Q.l.toSubmodule ≤ LinearMap.ker E := by
      rw [Q.levi_space]
      refine sup_le (fun y hy ↦ ?_) (iSup₂_le fun α hα y hy ↦ ?_)
      · change ⁅(C.includeCompact H : 𝔤), y⁆ = 0
        exact congrArg Subtype.val (LieModule.IsTrivial.trivial (C.includeCompact H) (⟨y, hy⟩ : Q.C.h))
      · change ⁅(C.includeCompact H : 𝔤), y⁆ = 0
        have he : ⁅(C.includeCompact H : 𝔤), y⁆ = α.1 (C.includeCompact H) • y :=
          IsKilling.lie_eq_smul_of_mem_rootSpace hy (C.includeCompact H)
        rw [he, hRoot α hα, zero_smul]
    apply (mem_maxTrivSubmodule ℂ Q.l Q.l _).mpr
    intro y
    apply Subtype.ext
    have he : ⁅(C.includeCompact H : 𝔤), (y : 𝔤)⁆ = 0 := hle y.property
    change ⁅(y : 𝔤), (C.includeCompact H : 𝔤)⁆ = 0
    rw [← lie_skew, he, neg_zero]
  · rw [C.form_agrees a x ha hx]
    exact congrArg Complex.re (hEval (x.comp C.projectCompact)).symm

/-- For a parabolic whose Levi roots are orthogonal to the prescribed
projected weight, any occurring compact type has at least the prescribed
projected norm. Equality forces the same projected parameter and the
least real parabolic grading. -/
theorem rightInduction_projectedNorm_le_at_central_parameter
    (Z : Representations.{u} Q.leviPair)
    (lam : W) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hμ : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ «λ»)
    (hq : C.ContainsLambdaAParabolic «λ»)
    (horth : ∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 → B₀ «λ» (C.root α) = 0)
    (n : ℕ) (T : Representations.{u} K) [FiniteDimensional ℂ T.V] (hT : T.IsIrreducible)
    (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ x : D.h, T.action (x : P.k) v = η x • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0)
    (b : (R).Base) (hb : ∀ α : Q.C.h.root, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α)
    («λ'» : C.Weight) (ha : C.IsDominantFor b (η + 2 • D.rho))
    («hλ'» : C.IsProjectionFor b
      (η + 2 • D.rho - (fullHalfSumFor (Q := Q) b).comp C.includeCompact) «λ'») :
    B₀ «λ» «λ» ≤ B₀ «λ'» «λ'» ∧
      (B₀ «λ'» «λ'» = B₀ «λ» «λ» →
        «λ'» = «λ» ∧ (η C.compactGrading).re = (μ C.compactGrading).re) := by
  obtain ⟨H, hH, hDef⟩ := C.exists_leviCentralCartan_representing_weight «λ» «hλ».2.1.1 horth
  obtain ⟨l, hl, _, he⟩ := C.rightInduction_leviCenter_grading Z lam hχ τ ξ hτ hτocc n T hT
    η v hv hcart hpos f hf
  have hη : C.IsRealWeight η := by
    intro x y hxy
    have hx := ha.1 x y hxy
    simpa only [two_smul, LinearMap.add_apply, Complex.add_im,
      C.isRealWeight_compactRho x y hxy, add_zero] using hx
  have hΔ : C.IsRealWeight (η - μ) := by
    intro x y hxy
    rw [LinearMap.sub_apply, Complex.sub_im, hη x y hxy,
      C.isRealWeight_of_isLambdaA «hλ» x y hxy, sub_self]
  have hsum (L : List Q.RadicalRoot) :
      ((L.map fun α ↦ C.root α.val H).sum).re =
        (L.map fun α ↦ B₀ «λ» (C.root α.val)).sum := by
    induction L with
    | nil => simp
    | cons α L ih =>
      simp only [List.map_cons, List.sum_cons, Complex.add_re, ih,
        ← hDef _ (C.isRealWeight_root α.val)]
  have hPair : B₀ «λ» (η - μ) = (l.map fun α ↦ B₀ «λ» (C.root α.val)).sum := by
    rw [hDef _ hΔ, LinearMap.sub_apply, hμ, hl H hH]
    exact hsum l
  have hr (α : Q.RadicalRoot) : 0 < B₀ «λ» (C.root α.val) :=
    C.weightForm_lambdaA_pos_of_positive_grading «λ» «hλ».2.1 hq α.val α.property
  have hn (L : List Q.RadicalRoot) : 0 ≤ (L.map fun α ↦ B₀ «λ» (C.root α.val)).sum := by
    induction L with
    | nil => simp
    | cons α L ih => exact add_nonneg (hr α).le ih
  have hd : 0 ≤ B₀ «λ» (η - μ) := hPair.symm ▸ hn l
  have ho : B₀ «λ» (μ + 2 • D.rho - C.rho (fun _ ↦ True)) = B₀ «λ» «λ» := by
    let u := μ + 2 • D.rho - C.rho (fun _ ↦ True)
    have hu : C.IsRealWeight u := fun x y hxy ↦ by
      rw [LinearMap.sub_apply, Complex.sub_im, «hλ».1.1 x y hxy,
        C.isRealWeight_chamberRho x y hxy, sub_zero]
    exact C.functional_eq_of_chamberProjection u «λ» hu «hλ».2 hq (B₀ «λ») horth
  have hmono := C.weightForm_shiftedProjection_ge b hb «λ» (η + 2 • D.rho) «λ'» «hλ».2.1 ha «hλ'»
  have hcross : B₀ «λ» «λ» + B₀ «λ» (η - μ) ≤ B₀ «λ» «λ'» := by
    simp only [map_sub, map_add] at ho hmono ⊢
    linarith
  have hnorm : B₀ «λ'» «λ'» = B₀ «λ» «λ» + 2 * B₀ «λ» («λ'» - «λ») + B₀ («λ'» - «λ») («λ'» - «λ») := by
    simp only [map_sub, LinearMap.sub_apply, D.symmetric.eq «λ'» «λ»]
    ring
  have hnonneg : 0 ≤ B₀ («λ'» - «λ») («λ'» - «λ») := by
    by_cases h : «λ'» - «λ» = 0
    · simp only [h, map_zero, le_refl]
    · exact (D.positive _ h).le
  have hlin : B₀ «λ» (η - μ) ≤ B₀ «λ» («λ'» - «λ») := by
    rw [map_sub (B₀ «λ») «λ'» «λ»]
    exact le_sub_iff_add_le.mpr ((add_comm _ _).le.trans hcross)
  refine ⟨by linarith, fun h ↦ ?_⟩
  have hSame : «λ'» = «λ» := by
    by_contra hne
    have hp := D.positive _ (sub_ne_zero.mpr hne)
    linarith
  have hZero : B₀ «λ» (η - μ) = 0 := by
    rw [hSame, sub_self, map_zero] at hlin
    exact le_antisymm hlin hd
  have hl₀ : l = [] := by
    cases l with
    | nil => rfl
    | cons a l =>
      have hpos : 0 < ((a :: l).map fun α ↦ B₀ «λ» (C.root α.val)).sum :=
        add_pos_of_pos_of_nonneg (hr a) (hn l)
      have hz := hPair.symm.trans hZero
      exact (hpos.ne' hz).elim
  refine ⟨hSame, ?_⟩
  rw [hμ]
  exact (he.mpr hl₀).symm

end ClassicalFPP.BottomLayerCartan

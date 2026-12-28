import ClassicalFPP.LowestTypeShiftDominance

noncomputable section

set_option maxHeartbeats 200000

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "B₀" => D.weightForm

/-- The restricted radical half-sum pairs with each radical root by
at least a common strictly positive constant. -/
theorem exists_radicalRho_weightForm_gap :
    ∃ ε : ℝ, 0 < ε ∧ ∀ α : Q.RadicalRoot,
      ε ≤ B₀ (Q.rhoU.comp C.includeCompact) (C.root α.val) := by
  classical
  let f (α : Q.RadicalRoot) := B₀ (Q.rhoU.comp C.includeCompact) (C.root α.val)
  have hpos (α : Q.RadicalRoot) : 0 < f α := by
    apply (C.weightForm_rhoU_nonneg_of_isPos α.val ?_).2 α.property
    by_contra hn
    let β := Q.C.rootSystem.reflectionPerm α.val α.val
    have hb : Q.C.rootBase.IsPos β := (RootPairing.Base.IsPos.neg_iff_not Q.C.rootBase α.val).mpr hn
    have he : Q.C.rootSystem.root β = -Q.C.rootSystem.root α.val :=
      Q.C.rootSystem.root_eq_neg_iff.mpr rfl
    have hg : β.1 Q.grading = -(α.val.1 Q.grading) := LinearMap.congr_fun he Q.grading
    have hh := Q.adapted β hb
    rw [hg, Complex.neg_re, neg_nonneg] at hh
    exact α.property.not_ge hh
  let S := insert (1 : ℝ) (Finset.univ.image f)
  have hn : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε := S.min' hn
  have he : ε ∈ S := Finset.min'_mem S hn
  refine ⟨ε, ?_, fun α ↦ Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ α)))⟩
  rcases Finset.mem_insert.mp he with h | h
  · exact h.symm ▸ zero_lt_one
  · obtain ⟨α, _, hα⟩ := Finset.mem_image.mp h
    exact hα ▸ hpos α

/-- Translation by the restricted radical half-sum translates the Levi
chamber projection by the same amount. -/
theorem isLeviLambdaA_add_radicalRho (ξ a : C.Weight) (hξ : C.IsLeviLambdaA ξ a) (c : ℝ) :
    let ω := Q.rhoU.comp C.includeCompact
    C.IsLeviLambdaA (ξ + c • ω) (a + c • ω) := by
  let ω := Q.rhoU.comp C.includeCompact
  let r := c • ω
  let roots := fun α : Q.C.h.root ↦ (α.1 Q.grading).re = 0
  have hreal : C.IsRealWeight r := C.realWeightSpace.smul_mem c C.isRealWeight_rhoU
  have hzero (α : Q.C.h.root) (hα : roots α) : B₀ r (C.root α) = 0 := by
    change B₀ (c • ω) (C.root α) = 0
    rw [map_smul, LinearMap.smul_apply, C.weightForm_rhoU_root_eq_zero α hα, smul_zero]
  have hadd (z : C.Weight) (hz : C.Dominant roots z) : C.Dominant roots (z + r) := by
    refine ⟨C.realWeightSpace.add_mem hz.1 hreal, fun α hα hp ↦ ?_⟩
    rw [map_add, LinearMap.add_apply, hzero α hα, add_zero]
    exact hz.2 α hα hp
  have hsub (z : C.Weight) (hz : C.Dominant roots z) : C.Dominant roots (z - r) := by
    refine ⟨C.realWeightSpace.sub_mem hz.1 hreal, fun α hα hp ↦ ?_⟩
    rw [map_sub, LinearMap.sub_apply, hzero α hα, sub_zero]
    exact hz.2 α hα hp
  change C.IsLeviLambdaA (ξ + r) (a + r)
  unfold IsLeviLambdaA
  let x := ξ + 2 • C.leviRhoCompact
  rw [show ξ + r + 2 • C.leviRhoCompact = x + r by dsimp [x]; abel]
  refine ⟨hadd x hξ.1, hadd a hξ.2.1, fun z hz ↦ ?_⟩
  have hp := hξ.2.2 (z - r) (hsub z hz)
  have hl : x + r - C.rho roots - (a + r) = x - C.rho roots - a := by abel
  have hr : x + r - C.rho roots - z = x - C.rho roots - (z - r) := by abel
  rw [hl, hr]
  exact hp

/-- Beyond a single integer threshold the translated Levi parameter
defines a compatible ambient chamber, and the same threshold gives
strict ordinary norm separation above the inducing grading. -/
theorem exists_radical_translation_threshold (ξ a : C.Weight) (hξ : C.IsLeviLambdaA ξ a) :
    let ω := Q.rhoU.comp C.includeCompact
    let μ₀ := ξ + C.noncompactShift
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      (∀ α : Q.RadicalRoot, ε ≤ B₀ ω (C.root α.val)) ∧
      ∀ n : ℕ, N ≤ n →
        let c : ℝ := 2 * (n : ℝ)
        let «λ» := (a + c • ω) + ω
        C.IsLambdaA (μ₀ + c • ω) «λ» ∧ C.ContainsLambdaAParabolic «λ» ∧
          D.cost μ₀ < 2 * c * ε := by
  classical
  let ω := Q.rhoU.comp C.includeCompact
  let μ₀ := ξ + C.noncompactShift
  obtain ⟨ε, hε, hroot⟩ := C.exists_radicalRho_weightForm_gap
  let f (α : Q.RadicalRoot) := -(B₀ a (C.root α.val))
  let S := insert (D.cost μ₀) (Finset.univ.image f)
  let hS : S.Nonempty := ⟨D.cost μ₀, Finset.mem_insert_self _ _⟩
  let M := S.max' hS
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  refine ⟨ε, N, hε, hroot, ?_⟩
  intro n hn
  let c : ℝ := 2 * n
  let «λ» := (a + c • ω) + ω
  have hn' : M < (n : ℝ) * ε := (div_lt_iff₀ hε).mp
    (hN.trans_le (by exact_mod_cast hn))
  have hnc : (n : ℝ) ≤ c := by
    change (n : ℝ) ≤ 2 * n
    rw [two_mul]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hc : 0 ≤ c := (Nat.cast_nonneg n).trans hnc
  have hM := hn'.trans_le (mul_le_mul_of_nonneg_right hnc hε.le)
  have hpositive (α : Q.C.h.root) (hα : 0 < (α.1 Q.grading).re) :
      0 < B₀ «λ» (C.root α) := by
    have hl : -(B₀ a (C.root α)) ≤ M :=
      Finset.le_max' S _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem f (Finset.mem_univ (⟨α, hα⟩ : Q.RadicalRoot))))
    have hω : ε ≤ B₀ ω (C.root α) := hroot ⟨α, hα⟩
    have hmon := mul_le_mul_of_nonneg_left hω hc
    change 0 < B₀ ((a + c • ω) + ω) (C.root α)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hsum := sub_pos.mpr (hl.trans_lt (hM.trans_le hmon))
    rw [sub_neg_eq_add, add_comm] at hsum
    exact add_pos hsum (hε.trans_le hω)
  have hdom : C.Dominant (fun _ ↦ True) «λ» := by
    refine ⟨C.realWeightSpace.add_mem
      (C.realWeightSpace.add_mem hξ.2.1.1 (C.realWeightSpace.smul_mem c C.isRealWeight_rhoU))
      C.isRealWeight_rhoU, fun α _ hα ↦ ?_⟩
    rcases (Q.adapted α hα).eq_or_lt with hz | hp
    · change 0 ≤ B₀ ((a + c • ω) + ω) (C.root α)
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
        map_smul, LinearMap.smul_apply, C.weightForm_rhoU_root_eq_zero α hz.symm,
        smul_zero, add_zero, add_zero]
      exact hξ.2.1.2 α hz.symm hα
    · exact (hpositive α hp).le
  have hq : C.ContainsLambdaAParabolic «λ» := by
    intro α hα
    by_contra! hnα
    let β := Q.C.rootSystem.reflectionPerm α α
    have he : Q.C.rootSystem.root β = -Q.C.rootSystem.root α :=
      Q.C.rootSystem.root_eq_neg_iff.mpr rfl
    have hg : β.1 Q.grading = -(α.1 Q.grading) := LinearMap.congr_fun he Q.grading
    have hβ := hpositive β (by rw [hg, Complex.neg_re]; exact neg_pos.mpr hnα)
    have hr : C.root β = -C.root α := by
      apply LinearMap.ext
      intro H
      exact LinearMap.congr_fun he (C.includeCompact H)
    rw [hr, map_neg, neg_pos] at hβ
    exact hβ.not_ge hα
  have hξ' : C.IsLeviLambdaA (ξ + c • ω) («λ» - ω) := by
    change C.IsLeviLambdaA (ξ + c • ω) (a + c • ω + ω - ω)
    rw [add_sub_cancel_right]
    exact C.isLeviLambdaA_add_radicalRho ξ a hξ c
  have hμ : μ₀ + c • ω = ξ + c • ω + C.noncompactShift := by dsimp [μ₀]; abel
  refine ⟨(C.isLambdaA_of_leviLambdaA_of_weightShift _ _ «λ» hξ' hμ hdom hq).1, hq, ?_⟩
  have hcost : D.cost μ₀ ≤ M := Finset.le_max' S _ (Finset.mem_insert_self _ _)
  have hcc : c ≤ 2 * c := by rw [two_mul]; exact le_add_of_nonneg_right hc
  exact hcost.trans_lt (hM.trans_le (mul_le_mul_of_nonneg_right hcc hε.le))

end ClassicalFPP.BottomLayerCartan

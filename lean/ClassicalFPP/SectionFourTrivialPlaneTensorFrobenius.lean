import ClassicalFPP.SectionFourTrivialPlaneSpectatorFrobenius

noncomputable section

open LieModule Module
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour.RealPlane

variable {U D : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [LieRingModule compactLie U] [LieModule ℂ compactLie U]
    [LieModule.IsIrreducible ℂ compactLie U]
    [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]

/-- For the lower plane type a Cartan- and reflection-equivariant
evaluation is determined by its positive extremal value. -/
theorem planeJointSourceMap_zero_of_highest_zero
    (φ : U →ₗ[ℂ] D) (hφ : IsPlaneCartanEvaluation φ) (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D)
    (hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆)
    (hRφ : IsPlaneReflectionEvaluation RU RD φ)
    (k : ℕ) (hS : PlaneFibreSmallWeights (D := D) k)
    (v : U) (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
    (hzero : φ v = 0) : φ = 0 := by
  have PN : compact_sl2.HasPrimitiveVectorWith v ((2 * k : ℕ) : ℂ) := by simpa using P
  have hHv : ⁅cartanH, RU v⁆ = -(2 * (k : ℂ)) • RU v := by
    have h := hRU v
    rw [P.lie_h, map_smul] at h
    apply neg_injective
    simpa only [neg_smul, neg_neg] using h.symm
  have hspan := Sl2Spectrum.highest_string_span compact_sl2 compact_sl2_spans (2 * (k : ℂ)) v P
  have hcycle := Sl2Spectrum.highest_string_lieSpan compact_sl2 compact_sl2_spans (2 * (k : ℂ)) v P
  have hmem : RU v ∈ LieSubmodule.lieSpan ℂ compactLie {v} := by
    change RU v ∈ (LieSubmodule.lieSpan ℂ compactLie {v}).toSubmodule
    rw [← hcycle, hspan]
    trivial
  have hline := eigenline_in_lieSpan (2 * (k : ℂ)) v P (2 * k)
    (RU v) hmem (by convert hHv using 1 <;> push_cast <;> congr 1 <;> ring)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hline
  have ha₀ : a ≠ 0 := by
    intro h
    rw [h, zero_smul] at ha
    exact P.ne_zero (RU.injective (ha.symm.trans RU.map_zero.symm))
  have hRu : φ (RU v) = 0 := by rw [hRφ, hzero, map_zero]
  have hneg : φ (((LieModule.toEnd ℂ compactLie U loweringF) ^ (2 * k)) v) = 0 := by
    have h := congrArg φ ha
    rw [map_smul, hRu] at h
    exact (smul_eq_zero.mp h).resolve_left ha₀
  apply LinearMap.ext
  intro w
  change φ w = 0
  have hw : w ∈ Submodule.span ℂ (Set.range (fun n : ℕ ↦
      ((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v)) := by rw [hspan]; trivial
  induction hw using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ h₀ h₁ => simp [h₀,h₁]
  | smul _ _ _ h => simp [h]
  | mem _ h =>
    obtain ⟨n,rfl⟩ := h
    by_cases h₁ : n = 0
    · subst n
      simpa using hzero
    by_cases h₂ : n = 2 * k
    · subst n
      exact hneg
    by_cases hn : n ≤ 2 * k
    · have hnR : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hn
      let q := (k : ℝ) - (n : ℝ)
      have hq₁ : q ≠ (k : ℝ) := by
        intro h
        apply h₁
        have he : (n : ℝ) = 0 := by dsimp [q] at h; linarith
        exact_mod_cast he
      have hq₂ : q ≠ -(k : ℝ) := by
        intro h
        apply h₂
        have he : (n : ℝ) = 2 * (k : ℝ) := by dsimp [q] at h; linarith
        exact_mod_cast he
      apply hS q (by dsimp [q]; linarith) (by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) n]) hq₁ hq₂
      simpa [q] using planeEvaluation_lowering_eigenvector φ hφ (k : ℂ) v P n
    · change φ (((LieModule.toEnd ℂ compactLie U loweringF) ^ n) v) = 0
      rw [highest_string_zero_of_gt (2 * k) v PN n (lt_of_not_ge hn), map_zero]

/-- A change on the second factor that commutes with the circle and
reflection also commutes with the lift. It suffices to compare the
positive overlap value of the raised evaluation. -/
theorem planeSourceTensorMap_equivariant_on_second_factor
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D)
    (hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆)
    (k : ℕ) (hk : 0 < k) (hS : PlaneFibreSmallWeights (D := D) k)
    (u : U) (P : compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ)))
    (φ : U ⊗[ℂ] W →ₗ[ℂ] D)
    (ψ : targetSubmodule (k : ℂ) u ⊗[ℂ] W →ₗ[ℂ] D)
    (hφ : ∀ w, IsPlaneCartanEvaluation ((TensorProduct.curry φ).flip w))
    (hφR : ∀ w, IsPlaneReflectionEvaluation RU RD ((TensorProduct.curry φ).flip w))
    (hmatch : ∀ w, (detectionEvaluation ((TensorProduct.curry φ).flip w)).comp
      (targetSubmodule (k : ℂ) u).incl.toLinearMap = (TensorProduct.curry ψ).flip w)
    (F : W →ₗ[ℂ] W) (G : D →ₗ[ℂ] D)
    (hGH : ∀ d, G ⁅planeH,d⁆ = ⁅planeH,G d⁆) (hGR : ∀ d, G (RD d) = RD (G d))
    (hψ : ∀ z w, ψ (z ⊗ₜ[ℂ] F w) = G (ψ (z ⊗ₜ[ℂ] w))) :
    ∀ z w, φ (z ⊗ₜ[ℂ] F w) = G (φ (z ⊗ₜ[ℂ] w)) := by
  intro z w
  let V := targetSubmodule (k : ℂ) u
  let v : V := ⟨targetHighest (k : ℂ) u, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  let f := (TensorProduct.curry φ).flip (F w)
  let g := G.comp ((TensorProduct.curry φ).flip w)
  have hcomp : g ∈ planeJointIntertwiners RU RD := by
    constructor
    · intro z
      change G (((TensorProduct.curry φ).flip w) ⁅cartanH,z⁆) = 2 • ⁅planeH,
        G (((TensorProduct.curry φ).flip w) z)⁆
      rw [hφ w, map_smul, hGH]
    · intro z
      change G (((TensorProduct.curry φ).flip w) (RU z)) = RD (G (((TensorProduct.curry φ).flip w) z))
      rw [hφR w, hGR]
  have he (w : W) : ψ (⁅loweringF,v⁆ ⊗ₜ[ℂ] w) = (8 * (k : ℂ)) • φ (u ⊗ₜ[ℂ] w) := by
    have h := DFunLike.congr_fun (hmatch w) ⁅loweringF,v⁆
    exact h.symm.trans (targetHighest_lowering_evaluation ((TensorProduct.curry φ).flip w) (k : ℂ) u)
  have hu : f u = g u := by
    change φ (u ⊗ₜ[ℂ] F w) = G (φ (u ⊗ₜ[ℂ] w))
    have hc : (8 * (k : ℂ)) ≠ 0 := mul_ne_zero (by norm_num)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk))
    apply smul_right_injective D hc
    change (8 * (k : ℂ)) • φ (u ⊗ₜ[ℂ] F w) = (8 * (k : ℂ)) • G (φ (u ⊗ₜ[ℂ] w))
    rw [← he, ← map_smul, ← he, hψ]
  have hf : f ∈ planeJointIntertwiners RU RD := ⟨hφ (F w), hφR (F w)⟩
  have hfg := (planeJointIntertwiners RU RD).sub_mem hf hcomp
  have hh := planeJointSourceMap_zero_of_highest_zero (f - g) hfg.1 RU RD hRU hfg.2 k hS u P
    (by change f u - g u = 0; rw [hu,sub_self])
  exact DFunLike.congr_fun (sub_eq_zero.mp hh) z

/-- The source evaluation of a plane exchange can be chosen linearly
in an arbitrary second compact factor. Consequently the calculation
of the two normalized coefficients applies to the full multiplicity
of a product compact type. -/
theorem exists_planeSourceTensorMap_matching_raisedEvaluation
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D) (RS : symmetricTracefree ≃ₗ[ℂ] symmetricTracefree)
    (hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆)
    (hRD : ∀ d, RD ⁅planeH, d⁆ = -⁅planeH, RD d⁆)
    (hRU₂ : ∀ u, RU (RU u) = u) (hRD₂ : ∀ d, RD (RD d) = d)
    (hRS : ∀ Y, activeCoordinate (RS Y) = activeCoordinate Y)
    (k : ℕ) (hk : 2 ≤ k) (hS : PlaneFibreSmallWeights (D := D) k)
    (u : U) (P : compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ)))
    (RV : targetSubmodule (k : ℂ) u ≃ₗ[ℂ] targetSubmodule (k : ℂ) u)
    (hRV : ∀ z, (RV z).val = TensorProduct.map RS.toLinearMap RU.toLinearMap z.val)
    (hRVH : ∀ z, RV ⁅cartanH, z⁆ = -⁅cartanH, RV z⁆)
    (ψ : targetSubmodule (k : ℂ) u ⊗[ℂ] W →ₗ[ℂ] D)
    (hψ : ∀ w, IsPlaneCartanEvaluation ((TensorProduct.curry ψ).flip w))
    (hψR : ∀ w, IsPlaneReflectionEvaluation RV RD ((TensorProduct.curry ψ).flip w)) :
    ∃ φ : U ⊗[ℂ] W →ₗ[ℂ] D,
      (∀ w, IsPlaneCartanEvaluation ((TensorProduct.curry φ).flip w)) ∧
      (∀ w, IsPlaneReflectionEvaluation RU RD ((TensorProduct.curry φ).flip w)) ∧
      (∀ w, (detectionEvaluation ((TensorProduct.curry φ).flip w)).comp
        (targetSubmodule (k : ℂ) u).incl.toLinearMap = (TensorProduct.curry ψ).flip w) ∧
      ∀ w, (TensorProduct.curry ψ).flip w ≠ 0 → φ (u ⊗ₜ[ℂ] w) ≠ 0 := by
  let V := targetSubmodule (k : ℂ) u
  let ψ₀ : W →ₗ[ℂ] (V →ₗ[ℂ] D) := (TensorProduct.curry ψ).flip
  have h (w : W) : ∃ f : U →ₗ[ℂ] D, IsPlaneCartanEvaluation f ∧
      IsPlaneReflectionEvaluation RU RD f ∧
      (detectionEvaluation f).comp V.incl.toLinearMap = ψ₀ w ∧
      (ψ₀ w ≠ 0 → f u ≠ 0) :=
    exists_planeSourceMap_matching_raisedEvaluation RU RD RS hRU hRD hRU₂ hRD₂ hRS
      k hk hS u P RV hRV hRVH (ψ₀ w) (hψ w) (hψR w)
  choose φ hφ hφR hm hnonzero using h
  let v : V := ⟨targetHighest (k : ℂ) u, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  have hc : (8 * (k : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have he (w : W) : ψ₀ w ⁅loweringF,v⁆ = (8 * (k : ℂ)) • φ w u := by
    rw [← hm w]
    exact targetHighest_lowering_evaluation (φ w) (k : ℂ) u
  have huniq (f g : U →ₗ[ℂ] D) (hf : f ∈ planeJointIntertwiners RU RD)
      (hg : g ∈ planeJointIntertwiners RU RD) (hval : f u = g u) : f = g := by
    have hsub := (planeJointIntertwiners RU RD).sub_mem hf hg
    apply sub_eq_zero.mp
    exact planeJointSourceMap_zero_of_highest_zero (f - g) hsub.1 RU RD hRU hsub.2 k hS u P
      (by change f u - g u = 0; rw [hval,sub_self])
  let F : W →ₗ[ℂ] (U →ₗ[ℂ] D) :=
    { toFun := φ
      map_add' := by
        intro a b
        apply huniq _ _ ⟨hφ _,hφR _⟩ ((planeJointIntertwiners RU RD).add_mem ⟨hφ a,hφR a⟩ ⟨hφ b,hφR b⟩)
        apply smul_right_injective _ hc
        change (8 * (k : ℂ)) • φ (a + b) u = (8 * (k : ℂ)) • (φ a u + φ b u)
        rw [← he, map_add, LinearMap.add_apply, smul_add, ← he, ← he]
      map_smul' := by
        intro c w
        apply huniq _ _ ⟨hφ _,hφR _⟩ ((planeJointIntertwiners RU RD).smul_mem c ⟨hφ w,hφR w⟩)
        apply smul_right_injective _ hc
        change (8 * (k : ℂ)) • φ (c • w) u = (8 * (k : ℂ)) • (c • φ w u)
        rw [← he, map_smul, LinearMap.smul_apply, smul_comm _ c, ← he] }
  let φ' := TensorProduct.lift F.flip
  have hF (w : W) : (TensorProduct.curry φ').flip w = φ w := by
    ext z
    rfl
  refine ⟨φ', fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_, fun w ↦ hnonzero w⟩
  · rw [hF]; exact hφ w
  · rw [hF]; exact hφR w
  · rw [hF]; exact hm w

end ClassicalFPP.SectionFour.RealPlane

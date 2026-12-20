import ClassicalFPP.SectionFourTrivialPlaneSpectatorEvaluation
import ClassicalFPP.SectionFourPlaneSourceMap

/-! The two compact evaluations with an arbitrary spectator coefficient. -/

noncomputable section

open LieModule Module
open scoped TensorProduct
set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClassicalFPP.SectionFour.RealPlane

variable {U D : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [LieRingModule compactLie U] [LieModule ℂ compactLie U]
  [LieModule.IsIrreducible ℂ compactLie U]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]

/-- A prescribed vector in the positive fibre weight determines a source
map equivariant for the circle and reflection. -/
theorem exists_planeSourceMap_of_eigenvector
    (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D)
    (hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆)
    (hRD : ∀ d, RD ⁅planeH, d⁆ = -⁅planeH, RD d⁆)
    (hRU₂ : ∀ u, RU (RU u) = u) (hRD₂ : ∀ d, RD (RD d) = d)
    (k : ℕ) (hk : 2 ≤ k) (hS : PlaneFibreInteriorWeightsVanish (D := D) k) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
    (z : D) (hz : ⁅planeH, z⁆ = (k : ℂ) • z) :
    ∃ φ : U →ₗ[ℂ] D, IsPlaneCartanEvaluation φ ∧ IsPlaneReflectionEvaluation RU RD φ ∧ φ v = z := by
  by_cases h0 : z = 0
  · subst z
    exact ⟨0, by intro; simp, by intro; simp, rfl⟩
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hF : ⁅planeF, z⁆ = 0 := hS ((k : ℝ) - 2) (by linarith) (by linarith) _
    (by simpa using planeSpectator_lower (k : ℂ) z hz)
  have Pz : plane_sl2.symm.HasPrimitiveVectorWith z (-(k : ℂ)) := by
    refine ⟨h0, ?_, hF⟩
    change ⁅-planeH, z⁆ = _
    rw [neg_lie, hz, neg_smul]
  exact exists_planeExtremalSourceMap RU RD hRU hRD hRU₂ hRD₂ k (by omega) v P z Pz
/-- The map of the raised type is determined by its value on the
positive overlap line, even with multiplicity in the fibre. -/
theorem jointPlaneTargetMap_zero_of_positive_zero
    (φ : U →ₗ[ℂ] D) (hφ : IsPlaneCartanEvaluation φ) (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D)
    (hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆)
    (hRφ : IsPlaneReflectionEvaluation RU RD φ)
    (k : ℕ) (hS : PlaneFibreSmallWeights (D := D) k)
    (v : U) (P : compact_sl2.HasPrimitiveVectorWith v (2 * ((k : ℂ) + 1)))
    (hpos : φ ⁅loweringF, v⁆ = 0) : φ = 0 := by
  have PN : compact_sl2.HasPrimitiveVectorWith v ((2 * (k + 1) : ℕ) : ℂ) := by simpa using P
  have hu : ⁅loweringF, v⁆ ≠ 0 := by
    simpa using PN.pow_toEnd_f_ne_zero_of_eq_nat (i := 1) rfl (by omega)
  have hRu : RU ⁅loweringF, v⁆ ≠ 0 := fun h ↦ hu (RU.injective (h.trans RU.map_zero.symm))
  have hHu : ⁅cartanH, ⁅loweringF, v⁆⁆ = (2 * (k : ℂ)) • ⁅loweringF, v⁆ := by
    convert P.lie_h_pow_toEnd_f 1 using 1 <;> simp <;> congr 1 <;> ring
  have hHR : ⁅cartanH, RU ⁅loweringF, v⁆⁆ = -(2 * (k : ℂ)) • RU ⁅loweringF, v⁆ := by
    have h := hRU ⁅loweringF, v⁆
    rw [hHu, map_smul] at h
    apply neg_injective
    simpa only [neg_smul, neg_neg] using h.symm
  have hspan := Sl2Spectrum.highest_string_span compact_sl2 compact_sl2_spans (2 * ((k : ℂ) + 1)) v P
  have hcycle := Sl2Spectrum.highest_string_lieSpan compact_sl2 compact_sl2_spans (2 * ((k : ℂ) + 1)) v P
  have hmem : RU ⁅loweringF, v⁆ ∈ LieSubmodule.lieSpan ℂ compactLie {v} := by
    change RU ⁅loweringF, v⁆ ∈ (LieSubmodule.lieSpan ℂ compactLie {v}).toSubmodule
    rw [← hcycle, hspan]
    trivial
  have hline := eigenline_in_lieSpan (2 * ((k : ℂ) + 1)) v P (2 * k + 1)
    (RU ⁅loweringF, v⁆) hmem (by convert hHR using 1 <;> push_cast <;> congr 1 <;> ring)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hline
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_smul] at ha
    exact hRu ha.symm
  have hRzero : φ (RU ⁅loweringF, v⁆) = 0 := by rw [hRφ, hpos, map_zero]
  have hneg : φ (((LieModule.toEnd ℂ compactLie U loweringF) ^ (2 * k + 1)) v) = 0 := by
    have h := congrArg φ ha
    rw [map_smul, hRzero] at h
    exact (smul_eq_zero.mp h).resolve_left ha0
  apply LinearMap.ext
  intro w
  change φ w = 0
  have hw : w ∈ Submodule.span ℂ (Set.range (fun m : ℕ ↦
      ((LieModule.toEnd ℂ compactLie U loweringF) ^ m) v)) := by rw [hspan]; trivial
  induction hw using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul _ _ _ h => simp [h]
  | mem _ hw =>
    obtain ⟨m, rfl⟩ := hw
    by_cases h₁ : m = 1
    · subst m
      simpa using hpos
    by_cases h₂ : m = 2 * k + 1
    · subst m
      exact hneg
    by_cases hm : m ≤ 2 * (k + 1)
    · have hmR : (m : ℝ) ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast hm
      let q := (k : ℝ) + 1 - (m : ℝ)
      have hqPlus : q ≠ (k : ℝ) := by
        intro h
        apply h₁
        have he : (m : ℝ) = 1 := by linarith [show q = (k : ℝ) + 1 - (m : ℝ) from rfl]
        exact_mod_cast he
      have hqMinus : q ≠ -(k : ℝ) := by
        intro h
        apply h₂
        have he : (m : ℝ) = 2 * (k : ℝ) + 1 := by linarith [show q = (k : ℝ) + 1 - (m : ℝ) from rfl]
        exact_mod_cast he
      apply hS q (by dsimp [q]; linarith) (by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) m]) hqPlus hqMinus
      simpa [q] using planeEvaluation_lowering_eigenvector φ hφ ((k : ℂ) + 1) v P m
    · change φ (((LieModule.toEnd ℂ compactLie U loweringF) ^ m) v) = 0
      rw [highest_string_zero_of_gt (2 * (k + 1)) v PN m (lt_of_not_ge hm), map_zero]

/-- Every raised fibre evaluation is the active-coordinate evaluation
of a source fibre map. Reflection determines the negative overlap
weight, and the factor $8k$ is the lowered highest-vector coefficient. -/
theorem exists_planeSourceMap_matching_raisedEvaluation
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
    (ψ : targetSubmodule (k : ℂ) u →ₗ[ℂ] D)
    (hψ : IsPlaneCartanEvaluation (W := targetSubmodule (k : ℂ) u) ψ)
    (hψR : ∀ z, ψ (RV z) = RD (ψ z)) :
    ∃ φ : U →ₗ[ℂ] D, IsPlaneCartanEvaluation φ ∧ IsPlaneReflectionEvaluation RU RD φ ∧
      (detectionEvaluation φ).comp (targetSubmodule (k : ℂ) u).incl.toLinearMap = ψ ∧
      (ψ ≠ 0 → φ u ≠ 0) := by
  let V := targetSubmodule (k : ℂ) u
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have PN : compact_sl2.HasPrimitiveVectorWith u ((2 * k : ℕ) : ℂ) := by simpa using P
  obtain ⟨χ, hχ, _, _⟩ := exists_compactHighestCoefficient (2 * k) u PN
  have hχ₀ : χ u ≠ 0 := by rw [hχ]; exact one_ne_zero
  letI : Module.Finite ℂ (symmetricTracefree ⊗[ℂ] U) :=
    Module.Finite.of_basis ((Module.finBasis ℂ symmetricTracefree).tensorProduct (Module.finBasis ℂ U))
  letI : Module.Finite ℂ V :=
    FiniteDimensional.of_injective (K := ℂ) (V := V) (V₂ := symmetricTracefree ⊗[ℂ] U)
      (V.incl.toLinearMap : V →ₗ[ℂ] symmetricTracefree ⊗[ℂ] U)
      (fun _ _ h ↦ Subtype.ext h)
  letI : LieModule.IsIrreducible ℂ compactLie V := targetSubmodule_irreducible χ k (by omega) u P hχ₀
  let v : V := ⟨targetHighest (k : ℂ) u, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  have Pa := targetHighest_primitive χ hk' u P hχ₀
  have Pv : compact_sl2.HasPrimitiveVectorWith v (2 * ((k : ℂ) + 1)) :=
    ⟨fun h ↦ Pa.ne_zero (congrArg Subtype.val h), Subtype.ext Pa.lie_h, Subtype.ext Pa.lie_e⟩
  let c : ℂ := 8 * (k : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) hk'
  let f := ψ ⁅loweringF, v⁆
  let z := c⁻¹ • f
  have hz : ⁅planeH, z⁆ = (k : ℂ) • z := by
    have h := targetMap_positive_weight ψ hψ k v Pv
    change ⁅planeH, c⁻¹ • f⁆ = (k : ℂ) • (c⁻¹ • f)
    rw [lie_smul, h, smul_comm]
  obtain ⟨φ, hφ, hφR, hφv⟩ := exists_planeSourceMap_of_eigenvector RU RD hRU hRD hRU₂ hRD₂
    k hk hS.interior u P z hz
  let δ : V →ₗ[ℂ] D := (detectionEvaluation φ).comp V.incl.toLinearMap
  have hδ : IsPlaneCartanEvaluation (W := V) δ :=
    fun (w : V) ↦ detectionEvaluation_cartan φ hφ w.val
  have hδR : IsPlaneReflectionEvaluation (U := V) RV RD δ := by
    intro w
    change detectionEvaluation φ (RV w).val = RD (detectionEvaluation φ w.val)
    rw [hRV]
    suffices h : (detectionEvaluation φ).comp (TensorProduct.map RS.toLinearMap RU.toLinearMap) =
        RD.toLinearMap.comp (detectionEvaluation φ) from LinearMap.congr_fun h w.val
    apply TensorProduct.ext'
    intro Y a
    change detectionEvaluation φ (RS Y ⊗ₜ[ℂ] RU a) = RD (detectionEvaluation φ (Y ⊗ₜ[ℂ] a))
    rw [detectionEvaluation_tmul, detectionEvaluation_tmul, hRS, hφR, map_smul]
  have hδv : δ ⁅loweringF, v⁆ = f := by
    change detectionEvaluation φ ⁅loweringF, targetHighest (k : ℂ) u⁆ = f
    rw [targetHighest_lowering_evaluation, hφv]
    change c • (c⁻¹ • f) = f
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hψR' : IsPlaneReflectionEvaluation (U := V) RV RD ψ := hψR
  have hδmem : δ ∈ planeJointIntertwiners (U := V) RV RD := ⟨hδ, hδR⟩
  have hψmem : ψ ∈ planeJointIntertwiners (U := V) RV RD := ⟨hψ, hψR'⟩
  have hDiff : δ - ψ ∈ planeJointIntertwiners (U := V) RV RD :=
    (planeJointIntertwiners (U := V) RV RD).sub_mem hδmem hψmem
  have hEq : δ - ψ = 0 := jointPlaneTargetMap_zero_of_positive_zero (U := V) (δ - ψ) hDiff.1 RV RD hRVH
    hDiff.2 k hS v Pv (by change δ ⁅loweringF, v⁆ - f = 0; rw [hδv, sub_self])
  refine ⟨φ, hφ, hφR, sub_eq_zero.mp hEq, ?_⟩
  intro hψ₀ hφ₀
  apply hψ₀
  apply jointPlaneTargetMap_zero_of_positive_zero (U := V) ψ hψ RV RD hRVH hψR' k hS v Pv
  change f = 0
  rw [← hδv]
  change detectionEvaluation φ ⁅loweringF, targetHighest (k : ℂ) u⁆ = 0
  rw [targetHighest_lowering_evaluation, hφ₀, smul_zero]
section NormalizedExchange

open Representation

variable {K S T : Type*} [Group K] [AddCommGroup S] [Module ℂ S]
  [AddCommGroup T] [Module ℂ T]
  (π : Representation ℂ K S) (π' : Representation ℂ K T)
  (τ : Representation ℂ K U) (α : Representation ℂ K symmetricTracefree)
  (Γ : Mat →ₗ⁅ℂ⁆ Module.End ℂ S) (Γ' : Mat →ₗ⁅ℂ⁆ Module.End ℂ T)
  (ε : S →ₗ[ℂ] D) (ε' : T →ₗ[ℂ] D)
  (A : π.IntertwiningMap π')

/-- Given algebraic compact reciprocity and the normalized action on
the two parabolics, the plane exchange separates the multiplicity of
the raised compact type with the whole inducing fibre. -/
theorem planeWall_raised_multiplicity_injective
    (hA : ∀ (Y : Mat) (z : S), A (Γ Y z) = Γ' Y (A z))
    (hsep : ∀ z z' : S, (∀ g, ε (π g z) = ε (π g z')) → z = z')
    (hΓ : ∀ g (Y : symmetricTracefree) (z : S), π g (Γ Y.val z) = Γ (α g Y).val (π g z))
    (x t : ℂ)
    (hP : ∀ (Y : planeParabolic) (z : S), ε (Γ Y.val z) =
      normalizedPlaneInducingAction (planeUntwistedAction (D := D)) x t Y (ε z))
    (hP' : ∀ (Y : oppositePlaneParabolic) (z : T), ε' (Γ' Y.val z) =
      normalizedOppositePlaneInducingAction (planeUntwistedAction (D := D)) x t Y (ε' z))
    (hK : ∀ (L : τ.IntertwiningMap π) (X : compactLie) (z : U), Γ X.val (L z) = L ⁅X, z⁆)
    (hK' : ∀ (L : τ.IntertwiningMap π') (X : compactLie) (z : U), Γ' X.val (L z) = L ⁅X, z⁆)
    (hNorm : ∀ (L : τ.IntertwiningMap π), ε'.comp (A.comp L).toLinearMap = ε.comp L.toLinearMap)
    (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D) (RS : symmetricTracefree ≃ₗ[ℂ] symmetricTracefree)
    (hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆)
    (hRD : ∀ d, RD ⁅planeH, d⁆ = -⁅planeH, RD d⁆)
    (hRU₂ : ∀ u, RU (RU u) = u) (hRD₂ : ∀ d, RD (RD d) = d)
    (hRS : ∀ Y, activeCoordinate (RS Y) = activeCoordinate Y)
    (hFrob : ∀ φ : U →ₗ[ℂ] D, IsPlaneCartanEvaluation φ → IsPlaneReflectionEvaluation RU RD φ →
      ∃ L : τ.IntertwiningMap π, ε.comp L.toLinearMap = φ)
    (k : ℕ) (hk : 2 ≤ k) (hS : PlaneFibreSmallWeights (D := D) k)
    (u : U) (P : compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ)))
    (RV : targetSubmodule (k : ℂ) u ≃ₗ[ℂ] targetSubmodule (k : ℂ) u)
    (hRV : ∀ z, (RV z).val = TensorProduct.map RS.toLinearMap RU.toLinearMap z.val)
    (hRVH : ∀ z, RV ⁅cartanH, z⁆ = -⁅cartanH, RV z⁆)
    (τ₁ : Representation ℂ K (targetSubmodule (k : ℂ) u))
    (hτ₁ : ∀ g z, (τ₁ g z).val = (α.tprod τ) g z.val)
    (hEval : ∀ f : τ₁.IntertwiningMap π, IsPlaneCartanEvaluation (ε.comp f.toLinearMap) ∧
      IsPlaneReflectionEvaluation RV RD (ε.comp f.toLinearMap))
    (hden : x - t + ((k : ℂ) + 1) / 2 ≠ 0) (hnum : x - t - ((k : ℂ) + 1) / 2 ≠ 0) :
    Function.Injective (IntertwiningMap.llcomp τ₁ π π' A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let ψ := ε.comp f.toLinearMap
  have hψ : ψ = 0 → f = 0 := by
    intro h
    ext w
    apply hsep
    intro g
    change ε (π g (f w)) = ε (π g 0)
    rw [map_zero, map_zero, ← f.isIntertwining]
    exact LinearMap.congr_fun h (τ₁ g w)
  by_contra hf₀
  have hn : ψ ≠ 0 := fun h ↦ hf₀ (hψ h)
  obtain ⟨φ, hφ, hφR, heval, hv⟩ := exists_planeSourceMap_matching_raisedEvaluation RU RD RS
    hRU hRD hRU₂ hRD₂ hRS k hk hS u P RV hRV hRVH ψ (hEval f).1 (hEval f).2
  obtain ⟨L, hL⟩ := hFrob φ hφ hφR
  have hLu : ε (L u) ≠ 0 := by
    change (ε.comp L.toLinearMap) u ≠ 0
    rw [hL]
    exact hv hn
  have hEq := planeWall_evaluation_transition π π' τ α Γ Γ' ε ε' A hA hsep hΓ L (A.comp L)
    (fun _ ↦ rfl) (hNorm L) x t hP hP' (hK L) (hK' (A.comp L)) k hk hS.interior u P hLu τ₁ hτ₁ f
    (by rw [hL]; exact heval.symm) hden
  change A.comp f = 0 at hf
  rw [hf] at hEq
  have hzero : ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • ψ = 0 := by
    simpa using hEq.symm
  exact hn ((smul_eq_zero.mp hzero).resolve_left (div_ne_zero hnum hden))

end NormalizedExchange
end ClassicalFPP.SectionFour.RealPlane

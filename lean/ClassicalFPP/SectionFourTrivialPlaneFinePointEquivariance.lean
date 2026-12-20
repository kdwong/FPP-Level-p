import ClassicalFPP.SectionFourTrivialPlaneOrthogonalTypes
import ClassicalFPP.SectionFourTrivialPlaneFrobeniusCoordinates
import ClassicalFPP.SectionFourLemma47CompactPointProductEquiv

noncomputable section

open Matrix LieModule WithConv Representation
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour.RealPlane

/-- If the inducing map respects the active Cartan and the reflection,
circle characters give equivariance on every point of the active
orthogonal plane. The remaining factors act separately. -/
theorem planeFine_equivariance_of_generators
    {K U W D : Type*} [Group K] [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup D] [Module ℂ D]
    [LieRingModule compactLie U] [LieModule ℂ compactLie U]
    [LieModule.IsIrreducible ℂ compactLie U] [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (τ : Representation ℂ K U) (ω : Representation ℂ K W) (π : Representation ℂ K D)
    (k : ℕ) (u : U) (P : compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ)))
    (C : ℂˣ →* K) (R : K) (F : Subgroup K)
    (hgen : ∀ g : K, ∃ z : ℂˣ, ∃ f : F, g = C z * f.val ∨ g = C z * R * f.val)
    (hτω : ∀ z w, ω (C z) w = w)
    (hRω : ∀ w, ω R w = w)
    (hCτ : ∀ (z : ℂˣ) (j : ℤ) (u : U), ⁅cartanH,u⁆ = (2 * (j : ℂ)) • u →
      τ (C z) u = ((z ^ j : ℂˣ) : ℂ) • u)
    (hCπ : ∀ (z : ℂˣ) (j : ℤ) (d : D), ⁅planeH,d⁆ = (j : ℂ) • d →
      π (C z) d = ((z ^ j : ℂˣ) : ℂ) • d)
    (φ : U ⊗[ℂ] W →ₗ[ℂ] D)
    (hφ : ∀ w, IsPlaneCartanEvaluation ((TensorProduct.curry φ).flip w))
    (hφR : ∀ u w, φ (τ R u ⊗ₜ[ℂ] w) = π R (φ (u ⊗ₜ[ℂ] w)))
    (hφF : ∀ (g : F) u w, φ (τ g.val u ⊗ₜ[ℂ] ω g.val w) = π g.val (φ (u ⊗ₜ[ℂ] w))) :
    ∀ g z, φ ((τ.tprod ω) g z) = π g (φ z) := by
  let ρ := τ.tprod ω
  have hcircle (z : ℂˣ) (w : W) :
      ∀ v, φ (τ (C z) v ⊗ₜ[ℂ] w) = π (C z) (φ (v ⊗ₜ[ℂ] w)) := by
    let ψ := (TensorProduct.curry φ).flip w
    let J := ψ.comp (τ (C z)) - (π (C z)).comp ψ
    have hJ : J.ker = ⊤ := by
      apply top_unique
      rw [← Sl2Spectrum.highest_string_span compact_sl2 compact_sl2_spans (2 * (k : ℂ)) u P]
      apply Submodule.span_le.mpr
      rintro _ ⟨m,rfl⟩
      let v := ((LieModule.toEnd ℂ compactLie U loweringF) ^ m) u
      let j : ℤ := (k : ℤ) - m
      have hv : ⁅cartanH,v⁆ = (2 * (j : ℂ)) • v := by
        simpa [v,j,Int.cast_sub,mul_sub] using P.lie_h_pow_toEnd_f m
      have hw : ⁅planeH,ψ v⁆ = (j : ℂ) • ψ v := by
        simpa [ψ,j,Int.cast_sub] using planeEvaluation_lowering_eigenvector ψ (hφ w) (k : ℂ) u P m
      change ψ (τ (C z) v) - π (C z) (ψ v) = 0
      rw [hCτ z j v hv,hCπ z j (ψ v) hw,map_smul,sub_self]
    have hψ : ψ.comp (τ (C z)) = (π (C z)).comp ψ :=
      sub_eq_zero.mp (LinearMap.ker_eq_top.mp hJ)
    exact fun v ↦ LinearMap.congr_fun hψ v
  let Pgood : Subgroup K :=
    { carrier := {g | ∀ z, φ (ρ g z) = π g (φ z)}
      one_mem' := by simp
      mul_mem' := fun ha hb z ↦ by
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
      inv_mem' := fun {g} hg z ↦ by
        specialize hg (ρ g⁻¹ z)
        rw [self_inv_apply] at hg
        exact (Representation.inv_self_apply π g (φ (ρ g⁻¹ z))).symm.trans
          (congrArg (π g⁻¹) hg.symm) }
  have hgood (g : K)
      (h : ∀ u w, φ (τ g u ⊗ₜ[ℂ] ω g w) = π g (φ (u ⊗ₜ[ℂ] w))) : g ∈ Pgood := by
    have hlin : φ.comp (ρ g) = (π g).comp φ := by
      apply TensorProduct.ext'
      exact h
    exact fun z ↦ LinearMap.congr_fun hlin z
  intro g z
  have hc (z : ℂˣ) : C z ∈ Pgood := hgood (C z) fun u w ↦ by
    rw [hτω]
    exact hcircle z w u
  have hr : R ∈ Pgood := hgood R fun u w ↦ by
    rw [hRω]
    exact hφR u w
  have hf (g : F) : g.val ∈ Pgood := hgood g.val (hφF g)
  obtain ⟨w,s,rfl | rfl⟩ := hgen g
  · exact Pgood.mul_mem (hc w) (hf s) z
  · exact Pgood.mul_mem (Pgood.mul_mem (hc w) hr) (hf s) z

/-- A common central sign on the two active degrees induces a
common scalar on every evaluation surviving the fine plane spectrum. -/
theorem planeFine_lineSign_on_evaluation
    {K U D : Type*} [Group K] [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup D] [Module ℂ D] [LieRingModule compactLie U] [LieModule ℂ compactLie U]
    [LieModule.IsIrreducible ℂ compactLie U] [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (τ : Representation ℂ K U) (k l : ℕ) (hl : l ≤ k+1)
    (u : U) (Pu : compact_sl2.HasPrimitiveVectorWith u (2 * (l : ℂ)))
    (hs : PlaneFibreSmallWeights (D := D) k)
    (M : K) (eigenvalue : ℂ)
    (hM : ∀ (j : ℤ) (v : U), ⁅cartanH,v⁆ = (2 * (j : ℂ)) • v →
      τ M v = (eigenvalue * (((-1 : ℂˣ) ^ j : ℂˣ) : ℂ)) • v)
    (φ : U →ₗ[ℂ] D) (hφ : IsPlaneCartanEvaluation φ) :
    φ.comp (τ M) = (eigenvalue * (-1 : ℂ) ^ k) • φ := by
  let H := φ.comp (τ M) - (eigenvalue * (-1 : ℂ) ^ k) • φ
  suffices h : H.ker = ⊤ from sub_eq_zero.mp (LinearMap.ker_eq_top.mp h)
  apply top_unique
  rw [← Sl2Spectrum.highest_string_span compact_sl2 compact_sl2_spans (2 * (l : ℂ)) u Pu]
  apply Submodule.span_le.mpr
  rintro _ ⟨m,rfl⟩
  let v := ((LieModule.toEnd ℂ compactLie U loweringF) ^ m) u
  let j : ℤ := (l : ℤ) - m
  have hv : ⁅cartanH,v⁆ = (2 * (j : ℂ)) • v := by
    simpa [v,j,Int.cast_sub,mul_sub] using Pu.lie_h_pow_toEnd_f m
  have hw : ⁅planeH,φ v⁆ = (j : ℂ) • φ v := by
    simpa [v,j,Int.cast_sub] using planeEvaluation_lowering_eigenvector φ hφ (l : ℂ) u Pu m
  change φ (τ M v) - (eigenvalue * (-1 : ℂ) ^ k) • φ v = 0
  rw [hM j v hv,map_smul]
  by_cases hm : m ≤ 2*l
  · have hj₀ : -(k : ℝ) - 1 ≤ (j : ℝ) := by
      have hb : (m : ℝ) ≤ 2 * l := by exact_mod_cast hm
      have hkl : (l : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hl
      simp [j]
      linarith
    have hj₁ : (j : ℝ) ≤ (k : ℝ) + 1 := by
      have hkl : (l : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hl
      simp [j]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    by_cases hj : j = (k : ℤ) ∨ j = -(k : ℤ)
    · rcases hj with hj | hj <;> rw [hj]
      · simp [zpow_natCast, Units.val_pow_eq_pow_val]
      · have hpow : (-1 : ℂˣ) ^ (-(k : ℤ)) = (-1 : ℂˣ) ^ k := by
          rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
        simp [hj, hpow, Units.val_pow_eq_pow_val]
    · push Not at hj
      have hz := hs j hj₀ hj₁
        (fun h ↦ hj.1 (by exact_mod_cast h)) (fun h ↦ hj.2 (by exact_mod_cast h))
        (φ v) (by simpa [Complex.ofReal_intCast] using hw)
      rw [hz,smul_zero,smul_zero,sub_self]
  · have hz : v = 0 := highest_string_zero_of_gt (2*l) u (by simpa using Pu) m (by omega)
    rw [hz,map_zero,smul_zero,smul_zero,sub_self]

end ClassicalFPP.SectionFour.RealPlane

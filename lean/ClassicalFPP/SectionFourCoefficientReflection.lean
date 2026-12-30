import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardRankOneMultiplicityFamily

/-! The quarter-rotation involution on the actual inducing coefficient
space, and the rational even and constant odd families. -/

noncomputable section
open Module Langlands.RealCoveringGroups
open scoped Topology

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  (C : Subgroup K) (τ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
  (q : K) (hq : ∀ c ∈ C, q * c * q⁻¹ ∈ C)

local notation "M" => Representation.IntertwiningMap (τ.comp C.subtype) (μ₀.comp C.subtype)

/-- Conjugation by the inverse quarter rotation on the original coefficient space. -/
def coefficientReflection : Module.End ℂ M where
  toFun φ :=
    { toLinearMap := (μ₀ q⁻¹).comp (φ.toLinearMap.comp (τ q))
      isIntertwining' c := by
        apply LinearMap.ext
        intro v
        let d : C := ⟨q * (c : K) * q⁻¹, hq _ c.property⟩
        have hqc : q * (c : K) = (d : K) * q := by dsimp [d]; group
        have hqd : q⁻¹ * (d : K) = (c : K) * q⁻¹ := by dsimp [d]; group
        have hf (w : V) : φ (τ (d : K) w) = μ₀ (d : K) (φ w) :=
          φ.isIntertwining (τ.comp C.subtype) (μ₀.comp C.subtype) d w
        change μ₀ q⁻¹ (φ (τ q (τ (c : K) v))) = μ₀ (c : K) (μ₀ q⁻¹ (φ (τ q v)))
        rw [← Module.End.mul_apply, ← map_mul, hqc, map_mul, Module.End.mul_apply, hf,
          ← Module.End.mul_apply, ← map_mul, hqd, map_mul, Module.End.mul_apply] }
  map_add' φ ψ := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change μ₀ q⁻¹ (φ (τ q v) + ψ (τ q v)) =
      μ₀ q⁻¹ (φ (τ q v)) + μ₀ q⁻¹ (ψ (τ q v))
    exact map_add _ _ _
  map_smul' c φ := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change μ₀ q⁻¹ (c • φ (τ q v)) = c • μ₀ q⁻¹ (φ (τ q v))
    exact map_smul _ _ _

theorem coefficientReflection_apply (φ : M) (v : V) :
    coefficientReflection C τ μ₀ q hq φ v = μ₀ q⁻¹ (φ (τ q v)) := rfl

/-- A square in the inducing subgroup makes the coefficient reflection an involution. -/
theorem coefficientReflection_involutive (hq₂ : q * q ∈ C) :
    Function.Involutive (coefficientReflection C τ μ₀ q hq) := by
  intro φ
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change μ₀ q⁻¹ (μ₀ q⁻¹ (φ (τ q (τ q v)))) = φ v
  have hc : φ (τ (q*q) v) = μ₀ (q*q) (φ v) :=
    φ.isIntertwining (τ.comp C.subtype) (μ₀.comp C.subtype) ⟨q*q, hq₂⟩ v
  simp only [← Module.End.mul_apply, ← map_mul]
  rw [hc, ← Module.End.mul_apply, ← map_mul]
  simp [mul_assoc]

theorem coefficientReflection_bijective (hq₂ : q*q ∈ C) :
    Function.Bijective (coefficientReflection C τ μ₀ q hq) :=
  (coefficientReflection_involutive C τ μ₀ q hq hq₂).bijective

/-- The even family retains the full coefficient space. -/
def evenCoefficientFamily (z : ℂ) : Module.End ℂ M :=
  (1+z)⁻¹ • (LinearMap.id + z • coefficientReflection C τ μ₀ q hq)

theorem evenCoefficientFamily_apply (z : ℂ) (φ : M) (v : V) :
    evenCoefficientFamily C τ μ₀ q hq z φ v =
      (1+z)⁻¹ • (φ v + z • (coefficientReflection C τ μ₀ q hq φ) v) := rfl

theorem evenCoefficientFamily_inverse_apply (hq₂ : q*q ∈ C) (z : ℂ)
    (hp : 1+z ≠ 0) (hm : 1-z ≠ 0) (φ : M) :
    evenCoefficientFamily C τ μ₀ q hq (-z)
      (evenCoefficientFamily C τ μ₀ q hq z φ) = φ := by
  let Q := coefficientReflection C τ μ₀ q hq
  have hQQ : Q (Q φ) = φ := coefficientReflection_involutive C τ μ₀ q hq hq₂ φ
  change (1 + -z)⁻¹ • ((1+z)⁻¹ • (φ + z • Q φ) +
    (-z) • Q ((1+z)⁻¹ • (φ + z • Q φ))) = φ
  rw [map_smul, map_add, map_smul, hQQ]
  have hc : (1-z)⁻¹ * (1+z)⁻¹ * (1-z*z) = 1 := by
    rw [show 1-z*z = (1-z)*(1+z) by ring]
    field_simp
  calc
    _ = ((1-z)⁻¹ * (1+z)⁻¹ * (1-z*z)) • φ := by module
    _ = φ := by rw [hc, one_smul]

theorem evenCoefficientFamily_bijective (hq₂ : q*q ∈ C) (z : ℂ)
    (hp : 1+z ≠ 0) (hm : 1-z ≠ 0) :
    Function.Bijective (evenCoefficientFamily C τ μ₀ q hq z) := by
  have hl := evenCoefficientFamily_inverse_apply C τ μ₀ q hq hq₂ z hp hm
  have hr := evenCoefficientFamily_inverse_apply C τ μ₀ q hq hq₂ (-z)
    (by simpa only [sub_eq_add_neg] using hm) (by simpa using hp)
  simp only [neg_neg] at hr
  exact ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩

theorem evenCoefficientFamily_zero : evenCoefficientFamily C τ μ₀ q hq 0 = LinearMap.id := by
  simp [evenCoefficientFamily]

/-- Regularity is stated after evaluation, hence is independent of any norm
chosen on the finite coefficient space. -/
theorem evenCoefficientFamily_analytic (z : ℂ) (hz : 1+z ≠ 0) (φ : M) (v : V) :
    AnalyticAt ℂ (fun w ↦ evenCoefficientFamily C τ μ₀ q hq w φ v) z := by
  have hden : AnalyticAt ℂ (fun w : ℂ ↦ 1+w) z := analyticAt_const.add analyticAt_id
  convert (hden.inv hz).smul (analyticAt_const.add
    (analyticAt_id.smul (analyticAt_const (v := coefficientReflection C τ μ₀ q hq φ v)))) using 1
  funext w
  rfl

theorem evenCoefficientFamily_meromorphic (φ : M) (v : V) :
    MeromorphicOn (fun w ↦ evenCoefficientFamily C τ μ₀ q hq w φ v) Set.univ := by
  have hid : MeromorphicOn (fun w : ℂ ↦ w) Set.univ := analyticOnNhd_id.meromorphicOn
  have hden : MeromorphicOn (fun w : ℂ ↦ 1+w) Set.univ := (MeromorphicOn.const 1).add hid
  convert hden.inv.smul ((MeromorphicOn.const (φ v)).add
    (hid.smul (MeromorphicOn.const (coefficientReflection C τ μ₀ q hq φ v)))) using 1
  funext w
  rfl

end ClassicalFPP.SectionFour

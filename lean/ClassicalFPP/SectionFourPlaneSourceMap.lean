import ClassicalFPP.SectionFourPlaneSourceCoefficient
import ClassicalFPP.SectionFourPlaneMultiplicity

/-! Construction of the inducing-fibre map from the two extremal circle weights. -/

noncomputable section
open LieModule Module

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {U D : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [LieRingModule compactLie U] [LieModule ℂ compactLie U]
  [LieModule.IsIrreducible ℂ compactLie U]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]

/-- A primitive source vector and a primitive inducing vector determine
a normalized fibre map compatible with the Cartan action and reflection. -/
theorem exists_planeExtremalSourceMap
    (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D)
    (hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆)
    (hRD : ∀ d, RD ⁅planeH, d⁆ = -⁅planeH, RD d⁆)
    (hRU₂ : ∀ u, RU (RU u) = u) (hRD₂ : ∀ d, RD (RD d) = d)
    (k : ℕ) (hk : 0 < k) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
    (vp : D) (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℕ) : ℂ))) :
    ∃ φ : U →ₗ[ℂ] D,
      IsPlaneCartanEvaluation φ ∧ IsPlaneReflectionEvaluation RU RD φ ∧ φ v = vp := by
  have PN : compact_sl2.HasPrimitiveVectorWith v ((2 * k : ℕ) : ℂ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using P
  obtain ⟨χ, hχv, _, hχH⟩ := exists_compactHighestCoefficient (2 * k) v PN
  have hχ (u : U) : χ ⁅cartanH, u⁆ = (2 * (k : ℂ)) * χ u := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hχH u
  have hχR (u : U) : χ (RU ⁅cartanH, u⁆) = -(2 * (k : ℂ)) * χ (RU u) := by
    rw [hRU, map_neg, hχ]
    ring
  have hp : ⁅planeH, vp⁆ = (k : ℂ) • vp := by
    have he := Pp.lie_h
    change ⁅-planeH, vp⁆ = -(k : ℂ) • vp at he
    simpa only [neg_lie, neg_smul, neg_inj] using he
  have hrp : ⁅planeH, RD vp⁆ = -(k : ℂ) • RD vp := by
    have he := hRD vp
    rw [hp, map_smul] at he
    simpa only [neg_smul] using neg_eq_iff_eq_neg.mp he.symm
  let φ : U →ₗ[ℂ] D := χ.smulRight vp + (χ.comp RU.toLinearMap).smulRight (RD vp)
  have hφ (u : U) : φ u = χ u • vp + χ (RU u) • RD vp := rfl
  have hχRv : χ (RU v) = 0 := by
    have he := hχR v
    rw [P.lie_h, map_smul, map_smul] at he
    have hz : (4 * (k : ℂ)) * χ (RU v) = 0 := by linear_combination he
    apply (mul_eq_zero.mp hz).resolve_left
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk))
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro u
    rw [hφ, hχ, hχR, hφ, lie_add, lie_smul, lie_smul, hp, hrp]
    module
  · intro u
    rw [hφ, hRU₂, hφ, map_add, map_smul, map_smul, hRD₂]
    exact add_comm _ _
  · rw [hφ, hχv, hχRv, one_smul, zero_smul, add_zero]

end ClassicalFPP.SectionFour.RealPlane

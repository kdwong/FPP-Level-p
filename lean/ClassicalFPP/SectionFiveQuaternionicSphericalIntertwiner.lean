import ClassicalFPP.SectionFiveQuaternionicSphericalDerivative
import ClassicalFPP.SectionFiveDeformation

/-! The spherical end scalar on the compact orbit of a first coordinate. -/

noncomputable section
open Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable (m : ℕ)
local notation "E" => EuclideanSpace ℝ (Fin (m + 1) × Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "K" => endQuaternionUnitaryGroup (m + 1) × unitary ℍ
local notation "κ" => ((m : ℝ) + 3 / 2)

def endQuaternionSphericalFirstSpace : Submodule ℂ C(S, ℂ) :=
  Submodule.span ℂ (Set.range (fun g : K ↦ endQuaternionSphericalRepresentation 0
    (endQuaternionCompactEmbedding g) (endQuaternionSphericalCoordinate 0)))

theorem endQuaternionSpherical_compact_eq (x y : ℝ) (g : K) (f : C(S, ℂ)) :
    endQuaternionSphericalRepresentation x (endQuaternionCompactEmbedding g) f =
      endQuaternionSphericalRepresentation y (endQuaternionCompactEmbedding g) f := by
  obtain ⟨A, u⟩ := g
  apply ContinuousMap.ext
  intro ζ
  rw [endQuaternionSphericalRepresentation_compact, endQuaternionSphericalRepresentation_compact]

variable (x : ℝ)
variable (J : (endQuaternionSphericalRepresentation (d := m + 1) x).IntertwiningMap
  (endQuaternionSphericalRepresentation (-x)))

theorem endQuaternionSphericalIntertwiner_apply (g : endQuaternionRankOneGroup (m + 1)) (f : C(S, ℂ)) :
    J (endQuaternionSphericalRepresentation x g f) = endQuaternionSphericalRepresentation (-x) g (J f) :=
  congrArg (fun L : C(S, ℂ) →ₗ[ℂ] C(S, ℂ) ↦ L f) (J.isIntertwining' g)

theorem endQuaternionSphericalIntertwiner_compact (g : K) (f : C(S, ℂ)) :
    J (endQuaternionSphericalRepresentation 0 (endQuaternionCompactEmbedding g) f) =
      endQuaternionSphericalRepresentation 0 (endQuaternionCompactEmbedding g) (J f) := by
  have h := endQuaternionSphericalIntertwiner_apply m x J (endQuaternionCompactEmbedding g) f
  simpa only [endQuaternionSpherical_compact_eq m x 0,
    endQuaternionSpherical_compact_eq m (-x) 0] using! h

theorem endQuaternionSphericalIntertwiner_relation (hJ : Continuous J)
    (h0 : J (ContinuousMap.const S 1) = ContinuousMap.const S 1) :
    (2 * (x + κ)) • J (endQuaternionSphericalCoordinate 0) =
      (2 * (κ - x)) • endQuaternionSphericalCoordinate 0 := by
  let L : C(S, ℂ) →L[ℝ] C(S, ℂ) :=
    { toLinearMap := J.toLinearMap.restrictScalars ℝ, cont := hJ }
  have h := L.hasFDerivAt.comp_hasDerivAt 0 (endQuaternionSpherical_constant_hasDerivAt m x)
  change HasDerivAt (fun t ↦ J (endQuaternionSphericalRepresentation x (endQuaternionBoost m t)
    (ContinuousMap.const S 1))) (J ((2 * x + 2 * m + 3) • endQuaternionSphericalCoordinate 0)) 0 at h
  have hs (r : ℝ) (f : C(S, ℂ)) : J (r • f) = r • J f := J.toLinearMap.map_smul_of_tower r f
  have he : HasDerivAt (fun t ↦ endQuaternionSphericalRepresentation (-x) (endQuaternionBoost m t)
      (ContinuousMap.const S 1)) ((2 * x + 2 * m + 3) • J (endQuaternionSphericalCoordinate 0)) 0 := by
    simpa only [endQuaternionSphericalIntertwiner_apply, h0, hs] using! h
  have hc := he.unique (endQuaternionSpherical_constant_hasDerivAt m (-x))
  have hp : 2 * x + 2 * m + 3 = 2 * (x + κ) := by ring
  have hn : 2 * (-x) + 2 * m + 3 = 2 * (κ - x) := by ring
  simpa only [hp, hn] using hc

theorem endQuaternionSphericalIntertwiner_scalar (hJ : Continuous J)
    (h0 : J (ContinuousMap.const S 1) = ContinuousMap.const S 1) (hx : x + κ ≠ 0) :
    J (endQuaternionSphericalCoordinate 0) =
      ((κ - x) / (κ + x)) • endQuaternionSphericalCoordinate 0 := by
  have h := endQuaternionSphericalIntertwiner_relation m x J hJ h0
  have hc : 2 * (x + κ) ≠ 0 := mul_ne_zero two_ne_zero hx
  have hx' : κ + x ≠ 0 := by simpa only [add_comm] using hx
  have hcoef : (2 * (x + κ))⁻¹ * (2 * (κ - x)) = (κ - x) / (κ + x) := by
    field_simp [hx, hx']
    ring
  calc
    _ = (2 * (x + κ))⁻¹ • ((2 * (x + κ)) • J (endQuaternionSphericalCoordinate 0)) := by
      apply ContinuousMap.ext
      intro ζ
      simp only [ContinuousMap.smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = (2 * (x + κ))⁻¹ • ((2 * (κ - x)) • endQuaternionSphericalCoordinate 0) := by rw [h]
    _ = _ := by
      apply ContinuousMap.ext
      intro ζ
      simp only [ContinuousMap.smul_apply, smul_smul, hcoef]

theorem endQuaternionSphericalIntertwiner_firstSpace_scalar (hJ : Continuous J)
    (h0 : J (ContinuousMap.const S 1) = ContinuousMap.const S 1) (hx : x + κ ≠ 0)
    {f : C(S, ℂ)} (hf : f ∈ endQuaternionSphericalFirstSpace m) :
    J f = ((κ - x) / (κ + x)) • f := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨g, rfl⟩
    rw [endQuaternionSphericalIntertwiner_compact,
      endQuaternionSphericalIntertwiner_scalar m x J hJ h0 hx]
    exact (endQuaternionSphericalAction 0 (endQuaternionCompactEmbedding g)).map_smul_of_tower _ _
  · simp
  · intro f g _ _ hf hg
    rw [map_add, hf, hg]
    apply ContinuousMap.ext
    intro ζ
    simp [smul_add]
  · intro c f _ hf
    rw [map_smul, hf]
    apply ContinuousMap.ext
    intro ζ
    simpa only [ContinuousMap.smul_apply] using smul_comm c ((κ - x) / (κ + x)) (f ζ)

theorem endQuaternionSphericalIntertwiner_firstSpace_injective (hJ : Continuous J)
    (h0 : J (ContinuousMap.const S 1) = ContinuousMap.const S 1) (hx : κ < x) :
    Set.InjOn J (endQuaternionSphericalFirstSpace m) := by
  have hk : 0 ≤ κ := by positivity
  have hx0 : x + κ ≠ 0 := by linarith
  have hc : (κ - x) / (κ + x) ≠ 0 := ne_of_lt (end_scalar hk hx).1
  intro f hf g hg h
  rw [endQuaternionSphericalIntertwiner_firstSpace_scalar m x J hJ h0 hx0 hf,
    endQuaternionSphericalIntertwiner_firstSpace_scalar m x J hJ h0 hx0 hg] at h
  apply ContinuousMap.ext
  intro ζ
  have he := congrArg (fun f : C(S, ℂ) ↦ ((κ - x) / (κ + x))⁻¹ • f ζ) h
  simpa only [ContinuousMap.smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul] using he

end ClassicalFPP.SectionFive

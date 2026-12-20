import ClassicalFPP.SectionFourPlaneOpposite

/-! The two inducing-action coefficients on the same actual target component. -/

noncomputable section
open LieModule Module
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {W D : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule compactLie W] [LieModule ℂ compactLie W]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]

def oppositePlaneInducingEvaluation (φ : W →ₗ[ℂ] D) (x t : ℂ) :
    symmetricTracefree ⊗[ℂ] W →ₗ[ℂ] D :=
  derivedPlaneEvaluation φ + (x - t - 3 / 2) • detectionEvaluation φ +
    (1 / 2 : ℂ) • (detectionEvaluation φ).comp compactCrossCasimir

/-- The opposite nilradical changes both the half-trace and the compact
part, while the original Levi action and its character are retained. -/
theorem oppositePlaneInducingEvaluation_tmul (φ : W →ₗ[ℂ] D) (x t : ℂ)
    (Y : symmetricTracefree) (w : W) :
    oppositePlaneInducingEvaluation φ x t (Y ⊗ₜ[ℂ] w) =
      normalizedOppositePlaneInducingAction (planeUntwistedAction (D := D)) x t
          (oppositePlaneParabolicPart Y) (φ w) - φ ⁅-compactTangent Y, w⁆ := by
  rw [normalizedOppositePlaneInducingAction_part, planeUntwistedAction_part]
  simp only [oppositePlaneInducingEvaluation, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, derivedPlaneEvaluation_tmul, detectionEvaluation_tmul,
    compactCrossCasimir_activeEvaluation, neg_lie, map_neg, smul_smul, activeCoordinate]
  module

variable [Module.Finite ℂ W] [LieModule.IsIrreducible ℂ compactLie W]

theorem oppositePlaneInducingEvaluation_on_target (φ : W →ₗ[ℂ] D)
    (hφ : IsPlaneCartanEvaluation φ) (k : ℕ) (hk : 0 < k) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : φ v ≠ 0)
    (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤) (x t : ℂ) :
    (oppositePlaneInducingEvaluation φ x t).comp (targetSubmodule (k : ℂ) v).incl.toLinearMap =
      (x - t - ((k : ℂ) + 1) / 2) •
        (detectionEvaluation φ).comp (targetSubmodule (k : ℂ) v).incl.toLinearMap := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk)
  have hc := targetSubmodule_crossCasimir φ hk0 v P hv
  apply LinearMap.ext
  intro w
  have hcw := LinearMap.congr_fun hc w
  change compactCrossCasimir w.val = (2 - (k : ℂ)) • w.val at hcw
  have hz := derivedPlaneEvaluation_vanishes_on_target φ hφ k hk v P hv vp vm Pp Pm hgen
    w.val w.property
  change derivedPlaneEvaluation φ w.val + (x - t - 3 / 2) • detectionEvaluation φ w.val +
    (1 / 2 : ℂ) • detectionEvaluation φ (compactCrossCasimir w.val) =
      (x - t - ((k : ℂ) + 1) / 2) • detectionEvaluation φ w.val
  rw [hz, hcw, map_smul]
  module

/-- Both coefficients are computed for the same original Levi character
and the same nonzero target evaluation. -/
theorem realPlane_inducing_evaluations (φ : W →ₗ[ℂ] D)
    (hφ : IsPlaneCartanEvaluation φ) (k : ℕ) (hk : 0 < k) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ))) (hv : φ v ≠ 0)
    (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤) (x t : ℂ) :
    ((fullPlaneInducingEvaluation φ x t).comp (targetSubmodule (k : ℂ) v).incl.toLinearMap =
      (x - t + ((k : ℂ) + 1) / 2) •
        (detectionEvaluation φ).comp (targetSubmodule (k : ℂ) v).incl.toLinearMap) ∧
    ((oppositePlaneInducingEvaluation φ x t).comp (targetSubmodule (k : ℂ) v).incl.toLinearMap =
      (x - t - ((k : ℂ) + 1) / 2) •
        (detectionEvaluation φ).comp (targetSubmodule (k : ℂ) v).incl.toLinearMap) :=
  ⟨fullPlaneInducingEvaluation_on_target φ hφ k hk v P hv vp vm Pp Pm hgen x t,
    oppositePlaneInducingEvaluation_on_target φ hφ k hk v P hv vp vm Pp Pm hgen x t⟩

end ClassicalFPP.SectionFour.RealPlane

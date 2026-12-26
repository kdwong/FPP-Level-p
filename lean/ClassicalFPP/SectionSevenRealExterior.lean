import ClassicalFPP.SectionSevenSplitVacuum
import ClassicalFPP.SectionSevenExteriorLift

/-! The positive determinant lift is real for the isotropic
splitting. Its action is determined by the vacuum and the
commutation relations with exterior multiplication. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
  ClassicalFPP.SectionSix
open scoped Classical MatrixGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

open Matrix

variable (n : ℕ)
local notation "C" => CliffordAlgebra (spinPolarizationForm n)
local notation "E" => ExteriorAlgebra ℂ (Fin n → ℂ)
local notation "F" => spinPolarizationCliffordEquiv n
local notation "τ" => splitConjugation n
local notation "ι₀" => CliffordAlgebra.ι (spinPolarizationForm n)

private theorem real_creation (A : GLPos (Fin n) ℝ) (v : Fin n → ℂ) :
    τ (exteriorLift n A : C) * ι₀ (v,0) =
      ι₀ ((positiveMatrix n A).val.mulVec v,0) * τ (exteriorLift n A : C) := by
  have h := congrArg (τ) (polarizedCliffordLift_creation n (positiveMatrix n A)
    (determinantRoot n A) (fun i ↦ starRingEnd ℂ (v i)))
  have hc : (fun i ↦ starRingEnd ℂ ((positiveMatrix n A).val.mulVec
      (fun j ↦ starRingEnd ℂ (v j)) i)) = (positiveMatrix n A).val.mulVec v := by
    funext i
    change starRingEnd ℂ (∑ j, (A.val.val i j : ℂ) * starRingEnd ℂ (v j)) =
      ∑ j, (A.val.val i j : ℂ) * v j
    simp
  simpa only [map_mul, splitConjugation_ι, hc, Pi.zero_apply, map_zero,
    starRingEnd_self_apply, show (fun _ : Fin n ↦ (0 : ℂ)) = (0 : Fin n → ℂ) from rfl]
    using! h

theorem exteriorLift_real (A : GLPos (Fin n) ℝ) :
    τ (exteriorLift n A : C) = (exteriorLift n A : C) := by
  let S := (exteriorLift n A : C)
  let z := (determinantRoot n A : ℂ)⁻¹
  have hv : (F) S 1 = z • (1 : E) := polarizedCliffordLift_vacuum n _ _
  have hz : starRingEnd ℂ z = z := by
    change starRingEnd ℂ (Real.sqrt A.val.val.det : ℂ)⁻¹ = (Real.sqrt A.val.val.det : ℂ)⁻¹
    simp
  have hc := conjugate_vacuum n S z hv
  rw [hz] at hc
  have act (s : C) (v : Fin n → ℂ) (x : E) (hs : s * ι₀ (v,0) =
      ι₀ ((positiveMatrix n A).val.mulVec v,0) * s) :
      (F) s (ExteriorAlgebra.ι ℂ v * x) =
        ExteriorAlgebra.ι ℂ ((positiveMatrix n A).val.mulVec v) * (F) s x := by
    have h := congrArg (fun a ↦ (F) a x) hs
    simpa only [map_mul, End.mul_apply, spinPolarizationCliffordEquiv_apply,
      spinPolarizationCliffordAction_creation, LinearMap.mulLeft_apply] using h
  apply (F).injective
  apply LinearMap.ext
  intro x
  change (F) (τ S) x = (F) S x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hv, hc]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | ι_mul x v hx =>
    exact (act _ v x (real_creation n A v)).trans
      ((congrArg (fun w : E ↦ ExteriorAlgebra.ι ℂ ((positiveMatrix n A).val.mulVec v) * w) hx).trans
        (act S v x (polarizedCliffordLift_creation n _ _ v)).symm)

/-- The real Clifford representative of the exterior action. -/
def realExterior : GLPos (Fin n) ℝ →* CliffordAlgebra (splitForm n) where
  toFun A := (real_of_fixed n (exteriorLift_real n A)).choose
  map_one' := by
    apply splitEmbedding_injective n
    rw [(real_of_fixed n (exteriorLift_real n 1)).choose_spec, map_one, map_one]
    rfl
  map_mul' A B := by
    apply splitEmbedding_injective n
    rw [map_mul (splitEmbedding n), (real_of_fixed n (exteriorLift_real n (A*B))).choose_spec,
      (real_of_fixed n (exteriorLift_real n A)).choose_spec,
      (real_of_fixed n (exteriorLift_real n B)).choose_spec, map_mul]
    rfl

theorem realExterior_embedding (A : GLPos (Fin n) ℝ) :
    splitEmbedding n (realExterior n A) = (exteriorLift n A : C) :=
  (real_of_fixed n (exteriorLift_real n A)).choose_spec

end ClassicalFPP.SectionSeven

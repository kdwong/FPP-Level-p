import SharedGK.Modules.Basic
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.BilinearStabilizerScheme
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix

/-! Regular functions on a bilinear stabilizer in continuous matrix coordinates. -/

noncomputable section
open Matrix Langlands.ClassicalAndExceptionalGroups WithConv
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV

variable {K : Type} [TopologicalSpace K] {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
local notation "O" => bilinearStabilizerCoordinateHopfAlgebra J
local notation "M" => bilinearStabilizerGenericMatrix J
local notation "R" => ContinuousMap K ℂ

private def functionEval (k : K) : R →ₐ[ℂ] ℂ where
  toFun f := f k
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- A point family with continuous entries and inverse entries defines
a point over the algebra of continuous functions. -/
theorem bilinear_regular (p : K → (O →ₐ[ℂ] ℂ))
    (u : K → Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ k, (M).map (p k) * u k = 1)
    (hx : Continuous fun k ↦ (M).map (p k)) (hy : Continuous u)
    (a : O) : Continuous fun k ↦ p k a := by
  let X : Matrix (Fin n) (Fin n) R := fun i j ↦
    ⟨fun k ↦ p k ((M) i j), (continuous_apply j).comp ((continuous_apply i).comp hx)⟩
  let Y : Matrix (Fin n) (Fin n) R := fun i j ↦
    ⟨fun k ↦ u k i j, (continuous_apply j).comp ((continuous_apply i).comp hy)⟩
  let ev (k : K) : Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) ℂ :=
    (functionEval k).toRingHom.mapMatrix
  have he {U V : Matrix (Fin n) (Fin n) R} (h : ∀ k, ev k U = ev k V) : U = V := by
    apply Matrix.ext
    intro i j
    apply ContinuousMap.ext
    intro k
    exact congrArg (fun T ↦ T i j) (h k)
  have hxy : X * Y = 1 := by
    apply he
    intro k
    rw [map_mul, map_one]
    exact hu k
  let G : Matrix.GeneralLinearGroup (Fin n) R := ⟨X,Y,hxy,mul_eq_one_comm.mp hxy⟩
  have hJ : G.val * J.map (algebraMap ℂ R) * G.val.transpose = J.map (algebraMap ℂ R) := by
    apply he
    intro k
    rw [map_mul, map_mul]
    let f : Matrix (Fin n) (Fin n) O →+* Matrix (Fin n) (Fin n) ℂ := (p k).toRingHom.mapMatrix
    have ht : f (J.map (algebraMap ℂ O)) = ev k (J.map (algebraMap ℂ R)) := by
      apply Matrix.ext
      intro i j
      exact (p k).commutes _
    have hv : (M) * J.map (algebraMap ℂ O) * (M).transpose = J.map (algebraMap ℂ O) :=
      bilinearStabilizerGenericMatrix_preserves J
    have h := congrArg f hv
    rw [map_mul, map_mul, ht] at h
    exact h
  let t := bilinearStabilizerEval R J G hJ
  have hp (k : K) : (functionEval k).comp t = p k := by
    apply bilinearStabilizerCoordinate_ext ℂ J
    change ((M).map t).map (functionEval k) = (M).map (p k)
    rw [show (M).map t = G.val from map_bilinearStabilizerGenericMatrix_eval R J G hJ]
    rfl
  exact (t a).continuous.congr fun k ↦ AlgHom.congr_fun (hp k) a

end ClassicalFPP.ABPTV

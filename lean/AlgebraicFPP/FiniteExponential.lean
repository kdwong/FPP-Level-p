import SharedGK.Modules.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Exponential series for a matrix coefficient of a linear endomorphism
with a finite-dimensional invariant subspace through the given vector. -/
noncomputable section
open Module NormedSpace
open scoped Nat
namespace ClassicalFPP.DerivationSeries
set_option autoImplicit false
set_option maxHeartbeats 550000

private theorem normed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →L[ℝ] V) (l : V →L[ℝ] ℝ) (v : V) :
    ∃ f : ℝ → ℝ, f 0 = l v ∧ HasDerivAt f (l (T v)) 0 ∧
    ∀ t, HasSum (fun n : ℕ ↦ (t^n / n !) * l ((T ^ n) v)) (f t) := by
  let E := l.comp (ContinuousLinearMap.apply ℝ V v)
  let f := fun t : ℝ ↦ E (exp (t • T))
  refine ⟨f,?_,?_,?_⟩
  · simp [f,E]
  · have h : HasDerivAt (fun t : ℝ ↦ exp (t • T)) T 0 := by
      simpa using hasDerivAt_exp_smul_const T (0 : ℝ)
    exact E.hasFDerivAt.comp_hasDerivAt 0 h
  intro t
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • T)).map E E.continuous
  simp only [Function.comp_def,map_smul,smul_pow,smul_eq_mul] at h
  convert h using 1
  funext n
  change _ = (n ! : ℝ)⁻¹ * (t^n * l ((T ^ n) v))
  ring

/-- No topology on the ambient space is required. -/
theorem finite_coefficient {A : Type*} [AddCommGroup A] [Module ℝ A]
    (T : End ℝ A) (l : Dual ℝ A) (a : A)
    (S : Submodule ℝ A) [FiniteDimensional ℝ S] (ha : a ∈ S)
    (hs : ∀ x ∈ S, T x ∈ S) :
    ∃ f : ℝ → ℝ, f 0 = l a ∧ HasDerivAt f (l (T a)) 0 ∧
    ∀ t, HasSum (fun n : ℕ ↦ (t^n / n !) * l ((T ^ n) a)) (f t) := by
  classical
  let F := Fin (finrank ℝ S) → ℝ
  let e : S ≃ₗ[ℝ] F := (finBasis ℝ S).equivFun
  let j : F →ₗ[ℝ] A := S.subtype.comp e.symm.toLinearMap
  let B : F →L[ℝ] F := LinearMap.toContinuousLinearMap (e.conj (T.restrict hs))
  let p : F →L[ℝ] ℝ := (l.comp j).toContinuousLinearMap
  let x : F := e ⟨a,ha⟩
  have hj (v : F) : j (B v) = T (j v) := by
    change ((e.symm (e (T.restrict hs (e.symm v)))) : A) = _
    rw [e.symm_apply_apply]
    rfl
  have hx : j x = a := congrArg Subtype.val (e.symm_apply_apply ⟨a,ha⟩)
  have hn (n : ℕ) : j ((B ^ n) x) = (T ^ n) a := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [pow_succ' B,pow_succ' T]
      change j (B ((B ^ n) x)) = T ((T ^ n) a)
      rw [hj,ih]
  obtain ⟨f,hf,hd,hv⟩ := normed B p x
  refine ⟨f,hf.trans (congrArg l hx),?_,fun t ↦ ?_⟩
  · change HasDerivAt f (l (j (B x))) 0 at hd
    rwa [hj,hx] at hd
  have h := hv t
  change HasSum (fun n : ℕ ↦ (t^n / n !) * l (j ((B ^ n) x))) (f t) at h
  simpa only [hn] using h

end ClassicalFPP.DerivationSeries

import ClassicalFPP.SphericalMomentsExpansion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Continuation of normalized moments on a locally finite representation. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

variable {d : ℝ} {x : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D : Module.End ℂ V} {J : ℕ → Module.Dual ℂ V}

/-- Every vector belongs to a finite-dimensional invariant subspace. -/
def LocallyFinite (D : Module.End ℂ V) : Prop :=
  ∀ v, ∃ W : Submodule ℂ V, v ∈ W ∧ FiniteDimensional ℂ W ∧ ∀ w ∈ W, D w ∈ W

/-- A sequence of linear functionals that satisfies the compact
Laplacian recurrence on a locally finite space has a unique continued
functional at each regular parameter. -/
theorem continuation (hd : 0 < d) (hx : Regular d x) (hf : LocallyFinite D)
    (hJ : ∀ m v, J m (D v) = eigen d m * (J m v - J (m-1) v)) :
    ∃! φ : Module.Dual ℂ V, ∀ v, HasValue x (fun m ↦ J m v) (φ v) := by
  have h (v : V) : ∃ z : ℂ, HasValue x (fun m ↦ J m v) z := by
    obtain ⟨W,hv,hfin,hw⟩ := hf v
    letI := hfin
    let E : Module.End ℂ W := D.restrict hw
    let u (m : ℕ) : Module.Dual ℂ W := (J m).comp W.subtype
    have hu : Recurrence d E.dualMap u := by
      intro m
      ext w
      exact hJ m w.val
    obtain ⟨y,hy⟩ := finite_continuation hd hx hu
    exact ⟨y ⟨v,hv⟩,hy (Module.Dual.eval ℂ W ⟨v,hv⟩)⟩
  choose a ha using h
  let φ : Module.Dual ℂ V :=
    { toFun := a
      map_add' := fun v w ↦ (ha (v+w)).unique (((ha v).add (ha w)).congr
        (fun m ↦ (map_add (J m) v w).symm))
      map_smul' := fun c w ↦ (ha (c • w)).unique (((HasValue.const x c).mul (ha w)).congr
        (fun m ↦ (map_smul (J m) c w).symm)) }
  refine ⟨φ,ha,fun ψ hψ ↦ ?_⟩
  exact LinearMap.ext fun w ↦ (hψ w).unique (ha w)

/-- An affine relation among matrix coefficients continues to every
regular value. -/
theorem continue_affine {φ : Module.Dual ℂ V}
    (hφ : ∀ v, HasValue x (fun m ↦ J m v) (φ v)) (v w : V)
    (h : ∀ m, J m v + (m : ℂ) * J m w = 0) :
    φ v + x * φ w = 0 :=
  ((hφ v).add ((HasValue.parameter x).mul (hφ w))).unique
    ((HasValue.const x 0).congr fun m ↦ (h m).symm)

end ClassicalFPP.SphericalMoments

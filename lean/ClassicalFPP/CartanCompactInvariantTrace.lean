import ClassicalFPP.ComplexSkewTrace
import ClassicalFPP.CartanHermitianForm

/-! Trace vanishing on real-defined invariant subspaces for compact tangents. -/

noncomputable section

open Complex LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.CartanPair

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair A₀ g₀)

/-- If a complex Lie subspace is defined over the original real form,
then the adjoint action of a compact tangent has zero trace on it. -/
theorem compact_trace_zero_on_real_subspace
    (U : Submodule ℂ (ℂ ⊗[ℝ] g₀))
    (hreal : ∀ v ∈ U, complexificationConjugation g₀ v ∈ U)
    (x : ℂ ⊗[ℝ] g₀)
    (hx : complexificationLieEquiv P.theta x = x)
    (A : Module.End ℂ U)
    (hA : ∀ v : U, (A v : ℂ ⊗[ℝ] g₀) = ⁅x, (v : ℂ ⊗[ℝ] g₀)⁆) :
    LinearMap.trace ℂ U A = 0 := by
  let g := ℂ ⊗[ℝ] g₀
  let θ := complexificationLieEquiv P.theta
  let c := complexificationConjugation g₀
  let κ := killingForm ℂ g
  have hθθ : ∀ v : g, θ (θ v) = v := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simpa only [map_add, hv, hw]
    | tmul a v =>
      simp only [θ, complexificationLieEquiv_tmul]
      rw [P.isCartan.1 v]
  let B : LinearMap.BilinForm ℂ U :=
    LinearMap.BilinForm.restrict (-(κ.compl₂ θ.toLinearMap)) U
  have hBsymm : B.IsSymm := ⟨by
    intro v w
    change -κ v.val (θ w.val) = -κ w.val (θ v.val)
    congr 1
    calc
      κ v.val (θ w.val) = κ (θ w.val) v.val :=
        LieModule.traceForm_comm ℂ g g _ _
      _ = κ w.val (θ v.val) := by
        have h := killingForm_of_equiv_apply θ w.val (θ v.val)
        rw [hθθ] at h
        exact h⟩
  have hBsep : B.SeparatingLeft := by
    intro v hv
    by_contra hne
    let cv : U := ⟨c v.val, hreal v.val v.property⟩
    have hcv : c v.val ≠ 0 := by
      intro hz
      apply hne
      apply Subtype.ext
      have hz' := congrArg c hz
      change v.val = 0
      simpa only [c, complexificationConjugation_involutive,
        map_zero] using hz'
    have hp := P.cartanHermitianForm_positive (c v.val) hcv
    have he : P.cartanHermitianForm (c v.val) (c v.val) = B v cv := by
      rw [P.cartanHermitianForm_eq]
      change -κ (c (c v.val)) (θ (c v.val)) = -κ v.val (θ (c v.val))
      rw [complexificationConjugation_involutive]
    rw [he, hv cv] at hp
    exact (lt_irrefl 0) (by simpa using hp)
  have hB : B.Nondegenerate := hBsymm.isRefl.nondegenerate_iff_separatingLeft.mpr hBsep
  apply complex_trace_eq_zero_of_bilinForm_skew B hB A
  intro v w
  have hκ := LieModule.traceForm_apply_lie_apply' ℂ g g x v.val (θ w.val)
  have hθbr : θ ⁅x, w.val⁆ = ⁅x, θ w.val⁆ := by
    rw [θ.map_lie, hx]
  change -κ (A v).val (θ w.val) = -(-κ v.val (θ (A w).val))
  rw [hA v, hA w, hθbr]
  rw [hκ]

end ClassicalFPP.CartanPair

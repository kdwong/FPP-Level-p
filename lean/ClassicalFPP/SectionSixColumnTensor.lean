import ClassicalFPP.SectionSixAdjointDetection

/-! The first-column operation on the real axes of the tensor product. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix.IntegralDatum.Column
variable {R : IntegralDatum} {I : Finset (Fin R.f)} (T : R.Column I)
  {G U : Type} [AddCommGroup G] [Module ℂ G] [AddCommGroup U] [Module ℂ U]
  (r : G →ₗ[ℂ] Fin R.f → Fin R.f → ℂ) (q : U →ₗ[ℂ] R.AxisWedge)

/-- Apply the small-axis contraction or exterior multiplication to
the first column. The large-axis vector is retained. The map \(r\)
is projection to the rectangle of real axes with its columns indexed
by the small axes. -/
def columnTensor : (G ⊗[ℂ] U) →ₗ[ℂ] T.Target :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun x v ↦ ∑ j, r x j ⊗ₜ[ℂ] T.op.act R j (q v))
    (fun x y v ↦ by simp only [map_add, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib])
    (fun c x v ↦ by simp only [map_smul, Pi.smul_apply, TensorProduct.smul_tmul',
      Finset.smul_sum])
    (fun x v w ↦ by simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib])
    (fun c x v ↦ by simp only [map_smul, TensorProduct.tmul_smul, Finset.smul_sum]))

theorem columnTensor_tmul (x : G) (v : U) :
    T.columnTensor r q (x ⊗ₜ[ℂ] v) = ∑ j, r x j ⊗ₜ[ℂ] T.op.act R j (q v) := rfl

theorem columnTensor_axis (x : G) (i : Fin R.f) (v : U)
    (h : ∀ j, r x j = if i = j then Pi.basisFun ℂ _ i else 0) :
    T.columnTensor r q (x ⊗ₜ[ℂ] v) = Pi.basisFun ℂ _ i ⊗ₜ[ℂ] T.op.act R i (q v) := by
  rw [T.columnTensor_tmul, Finset.sum_eq_single i]
  · rw [h, if_pos rfl]
  · intro j _ hji
    rw [h, if_neg hji.symm, TensorProduct.zero_tmul]
  · simp

/-- Only the signed line matters for the choice of normalization of
the first-column operation. -/
theorem columnTensor_normalization {z : ℂ} (hz : R.HodgeSign z)
    (a : Fin R.f → G) (ha : ∀ i ∈ I, ∀ j, r (a i) j =
      if i = j then Pi.basisFun ℂ _ i else 0)
    (w : U) (hw : q w ∈ R.axisFibre z) (hne : q w ≠ 0)
    (u : R.AxisWedge) (hu : u ∈ R.axisFibre z) :
    ∃ c : ℂ, ∀ i ∈ I, (c • T.columnTensor r q) (a i ⊗ₜ[ℂ] w) =
      Pi.basisFun ℂ _ i ⊗ₜ[ℂ] T.op.act R i u := by
  rw [T.fibre_eq_span hz] at hw hu
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hn : x ≠ 0 := fun h ↦ hne (hx.symm.trans (by rw [h, zero_smul]))
  refine ⟨y / x, fun i hi ↦ ?_⟩
  rw [LinearMap.smul_apply, T.columnTensor_axis r q (a i) i w (ha i hi), ← hx,
    map_smul, map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    smul_smul, div_mul_cancel₀ _ hn]

end ClassicalFPP.SectionSix.IntegralDatum.Column

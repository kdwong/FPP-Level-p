import ClassicalFPP.SectionSevenContraction

/-! Evaluation of the moving lines on the covering product of the
two compact spin groups. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {c : ℕ} {H K A M E X X' Y : Type} [Group H] [Group K]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup X'] [Module ℂ X'] [AddCommGroup Y] [Module ℂ Y]
    {p : H →* K} {α : Representation ℂ K A} {μ : Representation ℂ K M}
    {σ : Representation ℂ K (X' ⊗[ℂ] ((Fin c → ℂ) ⊗[ℂ] Y))}

/-- On the first row we contract by the Clifford operator. On the
second row we retain the entire vector-spin tensor product. -/
structure LineContraction (D : Contraction p α μ σ E (Fin c → ℂ) X Y)
    (I : Finset (Fin c)) (z : A) where
  axis : Fin c → E
  weight : D.projection z = ∑ i ∈ I, axis i ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin c) i
  clifford : Fin c → X ≃ₗ[ℂ] X'
  first : ∀ i x, D.contract (axis i ⊗ₜ[ℂ] x) = clifford i x
  second : ∀ y, D.contract' y = y

namespace LineContraction

variable {D : Contraction p α μ σ E (Fin c → ℂ) X Y}
    {I : Finset (Fin c)} {z : A} (L : LineContraction D I z)

theorem term (i : Fin c) (w : X ⊗[ℂ] Y) :
    TensorProduct.leftComm ℂ X' (Fin c → ℂ) Y
      (D.combine ((L.axis i ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin c) i) ⊗ₜ[ℂ] w)) =
        Pi.basisFun ℂ (Fin c) i ⊗ₜ[ℂ] (L.clifford i).rTensor Y w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [D.combine_apply, L.first, L.second, TensorProduct.leftComm_tmul,
      LinearEquiv.rTensor_tmul]
  | add a b ha hb =>
    rw [TensorProduct.tmul_add, map_add, map_add, ha, hb, map_add, TensorProduct.tmul_add]

include L in
theorem detects (hi : I.Nonempty) {w : M} (hw : w ≠ 0) :
    D.intertwiner (z ⊗ₜ[ℂ] w) ≠ 0 := by
  have hn : D.rows w ≠ 0 := fun h ↦ hw
    (D.rows.toLinearEquiv.injective (h.trans D.rows.toLinearEquiv.map_zero.symm))
  intro hz
  have h := congrArg (TensorProduct.leftComm ℂ X' (Fin c → ℂ) Y) hz
  rw [D.apply, L.weight, TensorProduct.sum_tmul, map_sum, map_sum, map_zero] at h
  simp_rw [L.term] at h
  exact line_detection hi L.clifford hn h

end LineContraction
end ClassicalFPP.SectionSeven

import ClassicalFPP.DiagonalLaurentWeights

/-! The parity of a differential weight of an algebraic torus.
The single coordinate equal to −1 is the full rotation on a
doubly covered plane. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

open private ClassicalFPP.diagonalCoefficient ClassicalFPP.diagonal_double_contraction
  from ClassicalFPP.DiagonalLaurentWeights

variable {I V : Type} [AddCommGroup V] [Module ℂ V]
local notation "T" => DiagonalLaurentCoordinate I
local notation "coeff" => ClassicalFPP.diagonalCoefficient

/-- Evaluation at the point with −1 on one coordinate and 1
on the others. -/
def halfTurn (i : I) : T →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (I → ℤ)
    { toFun := fun β ↦ (-1 : ℂ) ^ β.toAdd i
      map_one' := by change (-1 : ℂ) ^ (0 : ℤ) = 1; simp
      map_mul' := fun α β ↦ by
        change (-1 : ℂ) ^ (α.toAdd i + β.toAdd i) = _
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)] }

theorem halfTurn_monomial (i : I) (β : I → ℤ) :
    halfTurn i (diagonalLaurentMonomial β) = (-1 : ℂ) ^ β i := by
  simp [halfTurn, AddMonoidAlgebra.lift_single]

theorem nonzero_laurent_projection (c : TauCeti.Comodule ℂ T V)
    {v : V} (hv : v ≠ 0) : ∃ β, diagonalLaurentWeightProjection c β v ≠ 0 := by
  let _ := c
  by_contra! h
  let e := (TensorProduct.congr (LinearEquiv.refl ℂ V) (AddMonoidAlgebra.coeffLinearEquiv ℂ)).trans
    (TensorProduct.finsuppScalarRight ℂ ℂ V (I → ℤ))
  have he (z : V ⊗[ℂ] T) (β : I → ℤ) :
      (e z) β = LinearMap.tensorComponent (coeff β) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | tmul x y => simp [e,ClassicalFPP.diagonalCoefficient]
  have hz : c.coact v = 0 := by
    apply e.injective
    ext β
    rw [he,map_zero]
    exact h β
  apply hv
  have h' := counit_component (B := T) v
  change LinearMap.tensorComponent (Coalgebra.counit (R := ℂ)) (c.coact v) = v at h'
  rw [hz,map_zero] at h'
  exact h'.symm

theorem laurent_scalar (c : TauCeti.Comodule ℂ T V) (v : V) (β : I → ℤ)
    (hne : diagonalLaurentWeightProjection c β v ≠ 0)
    (f : T →ₗ[ℂ] ℂ) (s : ℂ) (h : LinearMap.tensorComponent f (c.coact v) = s • v) :
    s = f (diagonalLaurentMonomial β) := by
  let _ := c
  have hx : c.coact (LinearMap.tensorComponent f (c.coact v)) =
      LinearMap.tensorComponent f (c.coact.rTensor (T) (c.coact v)) := by
    rw [LinearMap.rTensor_def,LinearMap.tensorComponent_map,LinearMap.comp_id]
  have hc := (LinearEquiv.eq_symm_apply _).mpr (coassoc_apply (R := ℂ) (C := T) v)
  change c.coact.rTensor (T) (c.coact v) =
    (TensorProduct.assoc ℂ V (T) (T)).symm
      ((Coalgebra.comul (R := ℂ)).lTensor V (c.coact v)) at hc
  rw [hc,h,map_smul] at hx
  have he := congrArg (LinearMap.tensorComponent (coeff β)) hx
  rw [map_smul, ClassicalFPP.diagonal_double_contraction] at he
  exact smul_left_injective ℂ hne he

theorem odd_laurent_weight (c : TauCeti.Comodule ℂ T V)
    {v : V} (hv : v ≠ 0)
    (hg : ∀ i : I, LinearMap.tensorComponent (halfTurn i).toLinearMap (c.coact v) = -v)
    (z : I → ℂ) (he : ∀ i, LinearMap.tensorComponent (diagonalLaurentExponent i)
      (c.coact v) = z i • v) :
    ∃ β : I → ℤ, (∀ i, Odd (β i)) ∧ (∀ i, z i = (β i : ℂ)) ∧
      c.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
  obtain ⟨β,hβ⟩ := nonzero_laurent_projection c hv
  have hz (i) := (laurent_scalar c v β hβ _ _ (he i)).trans (diagonalLaurentExponent_monomial i β)
  refine ⟨β,fun i ↦ ?_,hz,diagonalLaurent_coact_of_eigen c β v (fun i ↦ by rw [he,hz])⟩
  have h : (-1 : ℂ) = halfTurn i (diagonalLaurentMonomial β) :=
    laurent_scalar c v β hβ (halfTurn i).toLinearMap (-1) (by rw [hg,neg_one_smul])
  rw [halfTurn_monomial] at h
  apply Int.not_even_iff_odd.mp
  intro h₀
  rw [h₀.neg_one_zpow] at h
  norm_num at h

end ClassicalFPP.SectionSeven

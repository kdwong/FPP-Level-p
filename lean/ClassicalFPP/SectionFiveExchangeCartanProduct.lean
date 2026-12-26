import ClassicalFPP.SectionFiveExchangeKernelProjection

/-! The alternating-tensor construction for the weight-zero exchange. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct BigOperators Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
local notation "P" => MvPolynomial ExchangeIndex ℂ
local notation "V" => ExchangeIndex → ℂ
local notation "S" => exchangePolynomialDegree (J := ExchangeIndex)

def exchangeCartanProductLinear (d : ℕ) : exchangeNoncompact (Fin 2) ⊗[ℂ] S d →ₗ[ℂ] P ⊗[ℂ] V :=
  TensorProduct.lift ((exchangeTensorMultiplication.flip.comp
    (exchangeBivector.comp (exchangeNoncompact (Fin 2)).incl.toLinearMap)).compl₂ (S d).incl.toLinearMap)

def exchangeCartanProduct (d : ℕ) :
    exchangeNoncompact (Fin 2) ⊗[ℂ] S d →ₗ⁅ℂ, exchangeLie⁆ P ⊗[ℂ] V where
  __ := exchangeCartanProductLinear d
  map_lie' {M} {t} := by
    change exchangeCartanProductLinear d ⁅M, t⁆ = ⁅M, exchangeCartanProductLinear d t⁆
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [lie_add, map_add, hx, hy]
    | tmul D p =>
      rw [TensorProduct.LieModule.lie_tmul_right, map_add]
      change exchangeTensorMultiplication p.val (exchangeBivector ⁅M.val, D.val⁆) +
          exchangeTensorMultiplication (SplitSymplecticEnd.definingDerivation M.val p.val)
            (exchangeBivector D.val) =
        ⁅M.val, exchangeTensorMultiplication p.val (exchangeBivector D.val)⁆
      have h := exchangeTensorMultiplication_equivariant M.val p.val (exchangeBivector D.val)
      rw [show ⁅M.val, exchangeBivector D.val⁆ = exchangeBivector ⁅M.val, D.val⁆ from
        exchangeBivector_equivariant M D.val] at h
      rw [h]
      abel

@[simp] theorem exchangeCartanProduct_tmul (d : ℕ) (D : exchangeNoncompact (Fin 2)) (p : S d) :
    exchangeCartanProduct d (D ⊗ₜ[ℂ] p) = exchangeTensorMultiplication p.val (exchangeBivector D.val) := rfl

theorem exchangeCartanProduct_symmetrization (d : ℕ) (t : exchangeNoncompact (Fin 2) ⊗[ℂ] S d) :
    exchangeSymmetrization (exchangeCartanProduct d t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul D p =>
    rw [exchangeCartanProduct_tmul, exchangeTensorMultiplication_symmetrization,
      exchangeBivector_symmetrization, mul_zero]

theorem exchangeCartanProduct_degree (d : ℕ) (t : exchangeNoncompact (Fin 2) ⊗[ℂ] S d) :
    ∃ u : S (d + 1) ⊗[ℂ] V, exchangeDegreeTensorInclusion (d + 1) u = exchangeCartanProduct d t := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by simp only [map_add, hu, hv]⟩
  | tmul D p =>
    obtain ⟨j, hj⟩ := exchangeMatrixTensor_degree (-D.val * Matrix.J (Fin 2) ℂ)
    obtain ⟨u, hu⟩ := exchangeTensorMultiplication_degree p.val p.property j
    refine ⟨u, ?_⟩
    rw [hu, hj]
    rfl

def exchangeZeroTransitionRaw (d : ℕ) :
    exchangeNoncompact (Fin 2) ⊗[ℂ] S d →ₗ⁅ℂ, exchangeLie⁆ P ⊗[ℂ] V :=
  (exchangeHookProjection d).comp (exchangeCartanProduct d)

theorem exchangeZeroTransitionRaw_degree (d : ℕ) (t : exchangeNoncompact (Fin 2) ⊗[ℂ] S d) :
    ∃ u : S (d + 1) ⊗[ℂ] V, exchangeDegreeTensorInclusion (d + 1) u = exchangeZeroTransitionRaw d t := by
  obtain ⟨u, hu⟩ := exchangeCartanProduct_degree d t
  obtain ⟨v, hv⟩ := exchangeHookProjection_degree d u
  refine ⟨v, ?_⟩
  rw [hv, hu]
  rfl

theorem exchangeZeroTransitionRaw_mem (d : ℕ) (t : exchangeNoncompact (Fin 2) ⊗[ℂ] S d) :
    exchangeZeroTransitionRaw d t ∈ exchangeHook (Fin 2) := by
  change exchangeSymmetrization (exchangeHookProjection d (exchangeCartanProduct d t)) = 0 ∧
    exchangeContraction (exchangeSymplecticForm (Fin 2))
      (exchangeHookProjection d (exchangeCartanProduct d t)) = 0
  constructor
  · rw [exchangeHookProjection_symmetrization, exchangeCartanProduct_symmetrization]
  · obtain ⟨u, hu⟩ := exchangeCartanProduct_degree d t
    rw [← hu]
    exact exchangeHookProjection_contraction d u

end ClassicalFPP.SectionFive

import ClassicalFPP.SectionFourCentralHalfRootSignCount

/-! Evaluation of the product of residual signs on the selected roots. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- On type-C roots, a coordinate sign contributes precisely when the
corresponding integer coefficient has absolute value one. -/
def integerRootSignValue {n : ℕ} (eps : Fin n → ℂ) (v : Fin n → ℤ) : ℂ :=
  ∏ i, if |v i| = 1 then eps i else 1

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {O T : Type} [CommRing O] [HopfAlgebra ℂ O]
    [CommRing T] [HopfAlgebra ℂ T]
    {I : OrdinaryInduction.SRV.InductionGeometry
      (centralOriginalCartanGeometry s hs hpos mu hmu hlen hform) O T}
    (K : OrdinaryInduction.SRV.HalfRootData I)
    (F : (centralCommonCartan s hs).root ≃
      {v : Fin n → ℤ // v ∈ integerSymplecticRootSet n})
    (hF : ∀ (beta : (centralCommonCartan s hs).root) (H : centralCommonCartan s hs),
      beta.1 H = integerCoordinateFunctional (centralCommonCartanCoordinates s hs) (F beta).val H)

include hF in
/-- Every residual sign has value one in the product over an arbitrary
allowed half-root choice, since each residual coordinate occurs 2s times. -/
theorem centralHalfRoot_sign_product_one (eps : Fin n → ℂ)
    (hsquare : ∀ i, eps i ^ 2 = 1)
    (hpaired : ∀ i, i.val < s ∨ n - s ≤ i.val → eps i = 1) :
    ∏ beta : K.chosen, integerRootSignValue eps (F beta.val).val = 1 := by
  unfold integerRootSignValue
  rw [Finset.prod_comm]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : i.val < s ∨ n - s ≤ i.val
  · simp [hpaired i hi]
  · have hell : s ≤ i.val ∧ i.val < n - s := by omega
    have hp : (∏ beta : K.chosen, if |(F beta.val).val i| = 1 then eps i else 1) =
        ∏ beta ∈ K.chosen, if |(F beta).val i| = 1 then eps i else 1 :=
      Finset.prod_coe_sort K.chosen (fun beta ↦ if |(F beta).val i| = 1 then eps i else 1)
    apply hp.trans
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
    have hc : (K.chosen.filter (fun beta ↦ |(F beta).val i| = 1)).card = 2 * s :=
      centralHalfRoot_residual_selected_count s hs hpos mu hmu hlen hform K F hF i hell
    calc
      _ = eps i ^ (2 * s) := congrArg (fun k : ℕ ↦ eps i ^ k) hc
      _ = 1 := by rw [pow_mul, hsquare i, one_pow]

end ClassicalFPP.SectionFour

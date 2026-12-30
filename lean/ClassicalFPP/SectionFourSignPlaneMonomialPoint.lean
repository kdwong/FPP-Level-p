import ClassicalFPP.OrdinaryDiscretePlaneTensor

/-! The action of diagonal and reflection points on the inducing tensor. -/

noncomputable section

open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour.RealPlane
open scoped TensorProduct Classical

set_option autoImplicit false

namespace ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

variable {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [Fintype I] [DecidableEq I] {P : GKCoordinates B g} [P.Presentation] {Z : Representations P}
    {plane : I → g →ₗ⁅ℂ⁆ planeLie}
    {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
    {χ : GroupLike ℂ B}

/-- If each plane point sends an isotropic basis vector to one scalar
multiple of an isotropic basis vector, the induced tensor basis transforms
by the corresponding powers and the line character. -/
theorem atPoint_basis_of_monomial {k : I → ℕ}
    (R : DiscretePlaneTensorRealization Z k plane compact χ) (hk : ∀ i, 0 < k i)
    (p : B →ₐ[ℂ] ℂ) (σ : I → Bool → Bool) (c : I → Bool → ℂ)
    (hp : ∀ i (t a : Bool),
      p (compact i (planeOrthogonalGenericMatrix (if t then 0 else 1) (if a then 0 else 1))) =
        if t = σ i a then c i a else 0)
    (u : I → Bool × ℕ) :
    atPoint p Z.coaction (R.basis u) =
      (p (χ : B) * ∏ i, c i (u i).1 ^ (k i + 2 * (u i).2)) •
        R.basis (fun i ↦ (σ i (u i).1, (u i).2)) := by
  let w : I → Bool := fun i ↦ σ i (u i).1
  have h (i : I) (t : Bool) :
      p (compact i (planeOrthogonalPowerCoefficient (k i + 2 * (u i).2) t (u i).1)) =
        if t = w i then c i (u i).1 ^ (k i + 2 * (u i).2) else 0 := by
    have hn : k i + 2 * (u i).2 ≠ 0 := by have := hk i; omega
    simp only [planeOrthogonalPowerCoefficient, map_pow, hp, w]
    split_ifs
    · rfl
    · exact zero_pow hn
  change LinearMap.tensorComponent p.toLinearMap (Z.coact (R.basis u)) = _
  rw [R.coaction, map_sum, Finset.sum_eq_single w]
  · simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_mul,
      map_prod, h, w, if_true]
  · intro t _ ht
    have hi : ∃ i, t i ≠ w i := by
      by_contra! he
      exact ht (funext he)
    obtain ⟨i, hi⟩ := hi
    simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_mul, map_prod, h]
    have hz : (∏ a, if t a = w a then c a (u a).1 ^ (k a + 2 * (u a).2) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hz, mul_zero, zero_smul]
  · simp

end ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

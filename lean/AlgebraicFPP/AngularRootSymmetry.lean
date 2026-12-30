import AlgebraicFPP.AngularRootLines

/-! Stabilizer signs and the equations common to an adjacent pair of chambers. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.OrdinaryInduction.Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)

namespace RootPair
variable {C} {i : Pos C} {θ : g ≃ₗ⁅ℂ⁆ g} (R : RootPair C i θ)

theorem positive_span : space C (root C i) = Submodule.span ℂ {R.E} :=
  space_span C (pos_dim C i) R.positive R.triple.e_ne_zero

theorem negative_span : space C (-root C i) = Submodule.span ℂ {-R.F} :=
  space_span C (neg_dim C i) (Submodule.neg_mem _ R.negative) (neg_ne_zero.mpr R.triple.f_ne_zero)

theorem fixed (hθ : ∀ x, θ (θ x) = x) :
    θ (angular R.E R.F) = angular R.E R.F := by
  have h := hθ R.E
  rw [R.reversed, map_neg, neg_eq_iff_eq_neg] at h
  rw [angular, map_smul, map_sub, R.reversed, h, neg_sub_neg]

theorem hyperplane (Y : C.h) (hy : root C i Y = 0) :
    ⁅angular R.E R.F,Y.val⁆ = 0 := by
  rw [← lie_skew (angular R.E R.F) Y.val, angular, lie_smul, lie_sub,
    space_bracket C R.positive, space_bracket C R.negative, LinearMap.neg_apply, hy,
    neg_zero, zero_smul, zero_smul, sub_zero, smul_zero, neg_zero]

theorem stabilizes (T : C.h) (ht : (root C i T).re = 0)
    (Y : g) (hy : Y ∈ Angular.positive C T) : ⁅angular R.E R.F,Y⁆ ∈ Angular.positive C T := by
  have hf : ((-root C i) T).re = 0 := by rw [LinearMap.neg_apply, Complex.neg_re, ht, neg_zero]
  rw [angular, smul_lie, sub_lie]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (lie_positive_of_zero C ht R.positive Y hy)
    (lie_positive_of_zero C hf R.negative Y hy))

/-- A compact element fixing the Cartan pointwise acts by a single
sign on both root lines. The scalar squares to one because the
bracket of the normalized vectors is fixed. -/
theorem sign (k : g ≃ₗ⁅ℂ⁆ g) (h : ∀ H : C.h, k H.val = H.val)
    (hk : ∀ x, k (θ x) = θ (k x)) :
    k (angular R.E R.F) = angular R.E R.F ∨ k (angular R.E R.F) = -angular R.E R.F := by
  have hE : k R.E ∈ space C (root C i) := by
    apply mem_space
    intro H
    have he := congrArg k (space_bracket C R.positive H)
    rw [LieEquiv.map_lie, h, map_smul] at he
    exact he
  rw [R.positive_span] at hE
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hE
  have he := ha.symm
  have hf : k R.F = a • R.F := by
    have hu := hk R.E
    rw [R.reversed, map_neg, he, map_smul, R.reversed, smul_neg, neg_inj] at hu
    exact hu
  have hsq : a ^ 2 = 1 := by
    have ht := congrArg k R.triple.lie_e_f
    rw [LieEquiv.map_lie, h, he, hf, smul_lie, lie_smul, smul_smul,
      R.triple.lie_e_f, ← pow_two] at ht
    exact smul_left_injective ℂ R.triple.h_ne_zero (ht.trans (one_smul _ _).symm)
  rw [angular, map_smul, map_sub, he, hf, ← smul_sub]
  rcases sq_eq_one_iff.mp hsq with ha | ha
  · left
    rw [ha, one_smul]
  · right
    rw [ha, neg_one_smul, smul_neg]

end RootPair
end ClassicalFPP.OrdinaryInduction.Angular

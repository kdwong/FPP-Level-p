import AlgebraicFPP.CartanAdjointRoots

/-! Real root combinations and the adjoint involution on a stable Cartan. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 400000

namespace ClassicalFPP.CartanPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (P : CartanPair A g) (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hC : P.StableCartan C)

/-- Every real linear combination of roots intertwines the adjoint
on the Cartan with ordinary complex conjugation. -/
theorem adjointCartan_real_weight (lam₀ : Dual ℂ C.h)
    (hlam : lam₀ ∈ C.rootSystem.rootSpan ℝ) (T : C.h) :
    lam₀ (P.adjointCartan C hC T) = conj (lam₀ T) := by
  change lam₀ ∈ Submodule.span ℝ (Set.range C.rootSystem.root) at hlam
  induction hlam using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact P.adjointCartan_root C hC a T
  | zero => simp
  | add _ _ _ _ hu hv =>
    rw [LinearMap.add_apply, LinearMap.add_apply, hu, hv, map_add]
  | smul r x _ hx =>
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hx,
      Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- The differential before subtracting the half sum of the positive
roots also intertwines the two conjugations. -/
theorem adjointCartan_normalized_weight (lam₀ : Dual ℂ C.h)
    (hlam : lam₀ - C.rho ∈ C.rootSystem.rootSpan ℝ) (T : C.h) :
    lam₀ (P.adjointCartan C hC T) = conj (lam₀ T) := by
  have hh : C.rho ∈ C.rootSystem.rootSpan ℝ := by
    unfold PositiveCartan.rho
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
    exact (C.rootSystem.rootSpan ℝ).smul_mem (1 / 2 : ℝ)
      (Submodule.sum_mem _ (fun a _ ↦ Submodule.subset_span ⟨a, rfl⟩))
  exact P.adjointCartan_real_weight C hC lam₀
    (by simpa only [sub_add_cancel] using (C.rootSystem.rootSpan ℝ).add_mem hlam hh) T

end ClassicalFPP.CartanPair

import AlgebraicFPP.CartanAdjointRoots
import ClassicalFPP.LeviChamberHalfSum
import ClassicalFPP.CartanHermitianForm

/-! The compact adjoint acts by conjugation on all real weights, including
the half-sum of positive roots. -/
noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false

namespace ClassicalFPP
namespace CartanPair

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hC : P.StableCartan C)

theorem adjointCartan_weight (ν : Dual ℂ C.h) (hl : ν ∈ C.rootSystem.rootSpan ℝ) (T : C.h) :
    ν (P.adjointCartan C hC T) = conj (ν T) := by
  induction hl using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨α,rfl⟩ := hx
    exact P.adjointCartan_root C hC α T
  | zero => simp
  | add x y _ _ hx hy => rw [LinearMap.add_apply,LinearMap.add_apply,map_add,hx,hy]
  | smul c x _ hx => rw [LinearMap.smul_apply,LinearMap.smul_apply,hx,Complex.real_smul,
      Complex.real_smul,map_mul,Complex.conj_ofReal]

theorem adjointCartan_rho (T : C.h) :
    C.rho (P.adjointCartan C hC T) = conj (C.rho T) := by
  simp only [PositiveCartan.rho,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,
    map_mul,map_sum,map_div₀,map_one,map_ofNat,P.adjointCartan_root C hC]

end CartanPair
end ClassicalFPP

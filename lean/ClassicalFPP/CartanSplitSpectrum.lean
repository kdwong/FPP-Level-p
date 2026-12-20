import ClassicalFPP.CartanHermitianForm
import ClassicalFPP.CompactGradingSpectrum

/-! The real adjoint spectrum of an element in the noncompact Cartan summand. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀)
  (S : g₀) (hS : P.theta S = -S)
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] S
local notation "θ" => complexificationLieEquiv P.theta
local notation "c" => complexificationConjugation g₀

include P hS

/-- The adjoint of a real noncompact element is self-adjoint for the
already constructed positive Cartan Hermitian form. -/
theorem split_adjoint_selfadjoint (x y : G) :
    P.cartanHermitianForm ⁅H, x⁆ y = P.cartanHermitianForm x ⁅H, y⁆ := by
  have hc : c H = H := by simp [complexificationConjugation_tmul]
  have ht : θ H = -H := by simp [complexificationLieEquiv_tmul, hS, TensorProduct.tmul_neg]
  rw [P.cartanHermitianForm_eq, P.cartanHermitianForm_eq,
    (c).map_lie, hc, (θ).map_lie, ht, neg_lie, map_neg, neg_neg]
  simpa only [neg_neg] using congrArg Neg.neg
    (LieModule.traceForm_apply_lie_apply' ℂ G G H (c x) (θ y))

/-- Every adjoint eigenvalue of the original real noncompact element
is real. -/
theorem split_adjoint_eigenvalue_real (z : ℂ) (v : G) (hv : v ≠ 0)
    (he : ⁅H, v⁆ = z • v) : z.im = 0 := by
  have hn : P.cartanHermitianForm v v ≠ 0 := by
    intro hz
    have hp := P.cartanHermitianForm_positive v hv
    rw [hz, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  have hm := P.split_adjoint_selfadjoint S hS v v
  rw [he] at hm
  have hm' : star z * P.cartanHermitianForm v v = z * P.cartanHermitianForm v v := by
    simpa only [map_smulₛₗ, map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, starRingEnd_apply] using hm
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ hn hm')

/-- The real adjoint eigenspaces span the original complexified Lie
algebra. This is a direct application of the existing Hermitian spectral theorem. -/
theorem split_adjoint_real_eigenspaces_eq_top :
    (⨆ r : ℝ, (LieAlgebra.ad ℂ G H).eigenspace (r : ℂ)) = ⊤ := by
  have htop : (⨆ z : ℂ, (LieAlgebra.ad ℂ G H).eigenspace z) = ⊤ :=
    hermitian_eigenspaces_eq_top P.cartanHermitianForm P.cartanHermitianForm_symm
      P.cartanHermitianForm_positive _ (P.split_adjoint_selfadjoint S hS)
  apply top_unique
  rw [← htop]
  refine iSup_le fun z v hv ↦ ?_
  by_cases hv0 : v = 0
  · simpa only [hv0] using (zero_mem (⨆ r : ℝ, (LieAlgebra.ad ℂ G H).eigenspace (r : ℂ)))
  · have hz := P.split_adjoint_eigenvalue_real S hS z v hv0
      (Module.End.mem_eigenspace_iff.mp hv)
    have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hz.symm)
    apply Submodule.mem_iSup_of_mem z.re
    rwa [he]

end ClassicalFPP.CartanPair

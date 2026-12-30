import AlgebraicFPP.CompactFullCartan
import AlgebraicFPP.RealCorootEvaluation
import ClassicalFPP.StrictHalfSum

/-! The full and compact half-sums agree under the Cartan isomorphism. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace CompactWeightData

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} (D : CompactWeightData P)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta

variable (hall : P.k = ⊤)

local notation "C" => D.fullOfCompact hall
variable (hD : D.HasKillingNorm)

theorem full_halfSum_compact :
    ((1 / 2 : ℂ) • ∑ a ∈ Finset.univ.filter (C).rootBase.IsPos, (C).rootSystem.root a).comp (D.compactLift hall).toLinearEquiv.toLinearMap = D.rho := by
  unfold rho
  ext T : 1
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  congr 1
  apply Finset.sum_equiv (D.compactRoots hall)
  · intro a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,D.compactRoots_positive hall]
  · intro a _
    rfl

theorem full_halfSum_real (a : (C).h.root) : (D.rho (D.coroot (D.compactRoots hall a))).im = 0 := by
  rw [← D.full_halfSum_compact hall,LinearMap.comp_apply]
  change (((1 / 2 : ℂ) • ∑ b ∈ Finset.univ.filter (C).rootBase.IsPos, (C).rootSystem.root b)
    (D.compactLift hall (D.coroot (D.compactRoots hall a)))).im = 0
  rw [D.compactRoots_coroot,LinearMap.smul_apply,smul_eq_mul,LinearMap.sum_apply,Complex.mul_im,
    Complex.im_sum,Finset.sum_eq_zero (fun b _ ↦ (C).root_coroot_real b a)]
  norm_num

theorem full_halfSum_positive (a : (C).h.root) (ha : (C).rootBase.IsPos a) :
    0 < (D.rho (D.coroot (D.compactRoots hall a))).re := by
  rw [← D.full_halfSum_compact hall,LinearMap.comp_apply]
  change 0 < (((1 / 2 : ℂ) • ∑ b ∈ Finset.univ.filter (C).rootBase.IsPos, (C).rootSystem.root b)
    (D.compactLift hall (D.coroot (D.compactRoots hall a)))).re
  rw [D.compactRoots_coroot]
  exact pairing_positive_halfSum (C).rootSystem (C).rootBase a ha

end CompactWeightData
end ClassicalFPP

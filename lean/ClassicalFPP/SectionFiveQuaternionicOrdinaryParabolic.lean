import ClassicalFPP.SectionFiveQuaternionicSplitElement
import ClassicalFPP.SectionFiveQuaternionicAdjointCompatibility
import ClassicalFPP.CartanSplitSpectrum
import ClassicalFPP.SplitAdjointParabolic

/-! The actual ordinary split parabolic and its compact tangent sum. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "S" => quaternionicResidualSplitElement s m d
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] S
local notation "θ" => complexificationLieEquiv (P).theta

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The ordinary parabolic defined by the actual paired real split
element, as the sum of its nonnegative adjoint eigenspaces. -/
def quaternionicResidualOrdinaryParabolic : LieSubalgebra ℂ G :=
  nonnegativeAdjointSubalgebra H

/-- The split element has a real adjoint eigenspace decomposition in
the original complexified quaternionic Lie algebra. -/
theorem quaternionicResidualSplit_real_eigenspaces_eq_top :
    (⨆ r : ℝ, (LieAlgebra.ad ℂ G H).eigenspace (r : ℂ)) = ⊤ :=
  (P).split_adjoint_real_eigenspaces_eq_top S (quaternionicResidualSplitElement_theta s m d)

/-- The actual ordinary parabolic and the original compact tangent
algebra span the ambient quaternionic Lie algebra. -/
theorem quaternionicResidualOrdinaryParabolic_compact_sum :
    (quaternionicResidualOrdinaryParabolic s m d).toSubmodule ⊔ (P).k.toSubmodule = ⊤ := by
  have hθ : Function.Involutive θ := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul c X => simp only [complexificationLieEquiv_tmul, (P).isCartan.1 X]
  have hS : (P).theta S = -S := quaternionicResidualSplitElement_theta s m d
  have hH : θ H = -H := by
    rw [complexificationLieEquiv_tmul, hS, TensorProduct.tmul_neg]
  have hk : (P).k.toSubmodule = Module.End.eigenspace (θ).toLinearMap 1 := by
    ext x
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact SectionFour.complexified_fixed_iff (P).theta (P).isCartan.1 x
  rw [hk]
  exact nonnegativeAdjoint_sup_fixed_eq_top θ hθ H hH
    (quaternionicResidualSplit_real_eigenspaces_eq_top s m d)

end ClassicalFPP.SectionFive

import AlgebraicFPP.WeightPointAction
import AlgebraicFPP.CompactKernelScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The compact point corresponding to an integral adjoint period. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct Real
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace CartanPair
open RationalComodule WeightLattice
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => ℂ ⊗[ℝ] g
local notation "ω₀" => (2 * (Real.pi : ℂ) * Complex.I)

/-- Evaluation at the angle $2\pi$ in the chosen compact Lie direction. -/
def compactPeriod (Y : P.k) : WithConv ((B) →ₐ[ℂ] ℂ) :=
  degreePoint (Complex.I • P.compactTangentEquiv Y) (2 * Real.pi)

theorem compactPeriod_weight (Y : P.k) {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (B) V) {z : ℂ} {v : V}
    (hv : P.compactRationalAction c Y v = z • v) :
    atPoint (P.compactPeriod Y).ofConv c v = Complex.exp (ω₀ * z) • v := by
  letI := c
  have he : lieAction V (P.compactTangentEquiv Y) v = z • v := hv
  unfold compactPeriod
  rw [show ω₀ * z = ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * z) by push_cast; ring]
  apply degreePoint_weight
  apply Module.End.eigenspace_le_maxGenEigenspace
  rw [Module.End.mem_eigenspace_iff,map_smul,LinearMap.smul_apply,he,smul_smul]

/-- An integral adjoint spectrum implies that the compact period
acts trivially on the entire Lie algebra. -/
theorem compactPeriod_adjoint (Y : P.k)
    (hs : (⨆ m : ℤ, (ad ℂ (G) Y.val).eigenspace (1 * (m : ℂ))) = ⊤)
    (Z : ℂ ⊗[ℝ] g) : atPoint (P.compactPeriod Y).ofConv P.adjoint Z = Z := by
  have hz : Z ∈ ⨆ m : ℤ, (ad ℂ (G) Y.val).eigenspace (1 * (m : ℂ)) := by rw [hs]; exact Submodule.mem_top
  induction hz using Submodule.iSup_induction' with
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | mem m X hx =>
    have he : ⁅Y.val,X⁆ = (m:ℂ) • X := by
      rw [one_mul] at hx
      exact Module.End.mem_eigenspace_iff.mp hx
    have hw : P.compactRationalAction P.adjoint Y X = (m:ℂ) • X := by
      exact (P.adjoint_differential (P.compactTangentEquiv Y) X).trans (by
        rw [P.compactTangentEquiv_inclusion,he])
    rw [P.compactPeriod_weight Y P.adjoint hw,mul_comm (ω₀),
      Complex.exp_int_mul_two_pi_mul_I,one_smul]

end CartanPair

end ClassicalFPP

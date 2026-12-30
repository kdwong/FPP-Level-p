import AlgebraicFPP.WeightPointReality
import SharedGK.HermitianForms.Hermitian
import SharedGK.Modules.Structure
import ClassicalFPP.PairHermitianDual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Module Langlands.LinearAlgebraicGroups TauCeti.Comodule WithConv
open scoped Classical ComplexConjugate Real
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.WeightLattice
open RationalComodule

variable {A l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A l} (R : P.Presentation) (Γ : PairConjugation P)

/-- A real compact Lie direction determines real group points with the
required eigenvalues in the adjoint representation. This remains valid in
the presence of a central kernel of the adjoint action. -/
theorem adjoint_degree_point (Y : l) (hY : Y ∈ P.inclusion.range)
    (hr : Γ.lie Y = Y) (t : ℝ) :
    ∃ k : R.K, Γ.coordinate.point (R.pointsEquiv k) = R.pointsEquiv k ∧
      ∀ (Z : l) (a : ℂ), ⁅Y,Z⁆ = a • Z →
        R.pair.adjoint k Z = Complex.exp (t*a) • Z := by
  obtain ⟨D,rfl⟩ := hY
  have hd : Γ.coordinate.tangent D = D :=
    R.injective ((Γ.inclusion D).symm.trans hr)
  obtain ⟨k,hk⟩ := R.pointsEquiv.surjective (degreePoint D t)
  refine ⟨k,by rw [hk]; exact degreePoint_real D Γ.coordinate hd t,?_⟩
  intro Z a h
  rw [← R.adjoint]
  change atPoint (R.pointsEquiv k).ofConv P.adjoint Z = _
  rw [hk]
  apply degreePoint_weight
  letI := P.adjoint
  apply Module.End.eigenspace_le_maxGenEigenspace
  rw [Module.End.mem_eigenspace_iff]
  exact (R.adjoint_differential D Z).trans h

/-- At angle π, the real point fixes the centralizer and negates every
vector on which the square of the infinitesimal action is minus one. -/
theorem adjoint_half_turn (Y : l) (hY : Y ∈ P.inclusion.range)
    (hr : Γ.lie Y = Y) :
    ∃ k : R.K, Γ.coordinate.point (R.pointsEquiv k) = R.pointsEquiv k ∧
      (∀ Z, ⁅Y,Z⁆ = 0 → R.pair.adjoint k Z = Z) ∧
      (∀ Z, ⁅Y,⁅Y,Z⁆⁆ = -Z → R.pair.adjoint k Z = -Z) := by
  obtain ⟨k,hk,h⟩ := adjoint_degree_point R Γ Y hY hr π
  refine ⟨k,hk,fun Z hz ↦ ?_,fun Z hz ↦ ?_⟩
  · simpa using h Z 0 (by rw [hz,zero_smul])
  have hp := h (Z - Complex.I • ⁅Y,Z⁆) Complex.I (by
    rw [lie_sub,lie_smul,hz,smul_neg,sub_neg_eq_add,smul_sub,smul_smul,
      Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,add_comm])
  have hn := h (Z + Complex.I • ⁅Y,Z⁆) (-Complex.I) (by
    rw [lie_add,lie_smul,hz,smul_neg,neg_smul,smul_add,smul_smul,
      Complex.I_mul_I,neg_one_smul]
    abel)
  rw [Complex.exp_pi_mul_I,neg_one_smul] at hp
  rw [mul_neg,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one,neg_one_smul] at hn
  have h₂ := congrArg₂ (· + ·) hp hn
  rw [← map_add, show (Z - Complex.I • ⁅Y,Z⁆) + (Z + Complex.I • ⁅Y,Z⁆) = Z+Z by abel, map_add] at h₂
  apply smul_right_injective l (two_ne_zero : (2 : ℂ) ≠ 0)
  dsimp only
  rw [two_smul,two_smul,h₂]
  abel

end ClassicalFPP.WeightLattice

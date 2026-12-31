import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLeviCoordinates

/-! The common compact plane generators on the actual ordinary Levi. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "Z" H:arg => SRV.elementCentralizer H
local notation "M" H:arg => splitLevi P H
local notation "B" H:arg => rationalStabilizerCoordinate P.adjoint H
local notation "u" H:arg => rationalStabilizerRestriction P.adjoint H

open PlaneRotation PairedLines Axes Matrix
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J} {F : SplitMatrices P r J}

namespace OrthogonalPlanes
variable (W : OrthogonalPlanes F R Q) (y : Fin r → ℝ)

local notation "H" => F.H y
local notation "L" => F.L.comp (Z (H)).incl

theorem all_commute (R : PairedLines (Fin r × Bool) J) (i : Fin r) :
    ⁅R.grade y,R.circle i⁆ = 0 := by
  rw [PairedLines.grade,Ring.lie_def,sub_eq_zero,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.smul_mul,Matrix.mul_smul]
  by_cases hn : n = i
  · rw [hn,R.circle_commute]
  have e := R.circle_disjoint (show n ≠ i from hn)
  rw [e.1,e.2]

include W

theorem exists_circles (θ : ℂ) :
    ∃ T : Fin r → AlgebraicGroupLieAlgebra ℂ (B (H)), ∀ i,
      F.L ((M (H)).inclusion (T i)).val = θ • R.circle i := by
  have h (i : Fin r) : ∃ d : AlgebraicGroupLieAlgebra ℂ (B (H)),
      F.L ((M (H)).inclusion d).val = θ • R.circle i := by
    obtain ⟨S⟩ := W.signed
    have hm : R.circle i ∈ skewAdjointMatricesLieSubalgebra Q := by
      rw [←R.two_circle S i]
      exact (Signed.two R S i).pair.frame.member _
    obtain ⟨X,hX⟩ := (W.image y _).mpr ⟨(skewAdjointMatricesLieSubalgebra Q).smul_mem θ hm,
      by rw [lie_smul,all_commute,smul_zero]⟩
    have hx : X ∈ (M (H)).inclusion.range := by
      rw [W.compact_range,hX,transpose_smul]
      have he : (R.circle i)ᵀ = -R.circle i := by simp [circle,skewUnit] <;> abel
      rw [he,smul_neg]
    obtain ⟨d,rfl⟩ := hx
    exact ⟨d,hX⟩
  choose T ht using h
  exact ⟨T,ht⟩

#print axioms exists_circles
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading

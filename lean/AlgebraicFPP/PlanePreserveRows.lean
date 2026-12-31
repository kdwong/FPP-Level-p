import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpinLift

/-! Orthogonality and preservation of the two definite rows. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 310000
set_option maxRecDepth 3000

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
open PlaneRotation PairedLines Axes Matrix
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J} {F : SplitMatrices P r J}


namespace OrthogonalPlanes
variable (W : OrthogonalPlanes F R Q) (S : Signed R Q 1)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J → ℂ))
    (hd : ∀ D, deriv c D = F.L (P.inclusion D))

variable (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x=x → x=0 ∨ x=1)

omit [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] in
include W hd hs hc in
theorem preserves_rows (k : WithConv ((C) →ₐ[ℂ] ℂ)) :
    Q * array c k = array c k * Q ∧ (array c k)ᵀ * array c k = 1 := by
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (C)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  refine ⟨(intertwine c hs hc c Q ?_ k).symm,orthogonal c hs hc (W.skew c hd) k⟩
  intro D
  have ht : deriv c D ∈ skewAdjointMatricesLieSubalgebra Q :=
    (W.range _).mp ⟨_,(hd D).symm⟩
  rw [mem_skewAdjointMatricesLieSubalgebra,mem_skewAdjointMatricesSubmodule] at ht
  change (deriv c D)ᵀ * Q = Q * (-deriv c D) at ht
  rw [W.skew c hd,Matrix.neg_mul,Matrix.mul_neg,neg_inj] at ht
  exact ht

#print axioms preserves_rows
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading

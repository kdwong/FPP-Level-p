import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneKillingParameter
import AlgebraicFPP.IntegralFlagParameter

/-! Collect the weights of the two real axes in each plane. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace ClassicalFPP.MatrixResolution
variable {ι J ι' : Type} [Fintype ι] [Fintype ι'] [Fintype J] [DecidableEq J]
  (U : MatrixResolution ι J) (p : ι → ι')

def grouped : MatrixResolution ι' J where
  e y := ∑ i, if p i = y then U.e i else 0
  total := by
    rw [Finset.sum_comm]
    simpa using U.total

theorem grading_grouped {H : Matrix J J ℂ} {d : ι' → ℝ}
    (h : U.Grading H (d ∘ p)) : (U.grouped p).Grading H d := by
  constructor
  · intro j
    simp only [grouped, Matrix.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split
    · next he => subst j; exact h.left i
    · rw [Matrix.mul_zero,smul_zero]
  · intro j
    simp only [grouped, Matrix.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split
    · next he => subst j; exact h.right i
    · rw [Matrix.zero_mul,smul_zero]

end ClassicalFPP.MatrixResolution

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
namespace SplitMatrices

variable (F : SplitMatrices P r J) {m : ℕ} (p : Fin r → Fin m)

def groupSpaces : Spaces r → Spaces m :=
  Option.map (Sum.map p p)

theorem eigenvalue_group (z : Fin m → ℝ) :
    eigenvalue (z ∘ p) = eigenvalue z ∘ groupSpaces p := by
  funext i
  rcases i with _ | (i|i) <;> rfl

def grouped : SplitMatrices P m J where
  L := F.L
  faithful := F.faithful
  H z := F.H (z ∘ p)
  real z := F.real _
  split z := F.split _
  R := F.R.grouped (groupSpaces p)
  axes z := F.R.grading_grouped _ (by rw [← eigenvalue_group]; exact F.axes _)
  adjoint := F.adjoint

theorem grouped_axis (k : Fin m) :
    (F.grouped p).axis k = ∑ i, if p i = k then F.axis i else 0 := by
  change F.H (Pi.single k 1 ∘ p) = _
  rw [F.expand]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, Pi.single_apply]
  split <;> simp

#print axioms grouped_axis
end SplitMatrices
end ClassicalFPP.OrdinaryGrading

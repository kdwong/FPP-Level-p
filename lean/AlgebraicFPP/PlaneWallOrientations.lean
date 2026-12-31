import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallHeights
import AlgebraicFPP.PlaneLeviCoordinates

/-! The two matrix orientations of the normal in the coarse centralizer. -/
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

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

namespace OrthogonalPlanes
open PairedLines Wall
variable {F : SplitMatrices P r J} {R : PairedLines (Fin r × Bool) J} {Θ : Matrix J J ℂ}
  (W : OrthogonalPlanes F R Θ)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Ix" => Fin r ⊕ Fin r
local notation "ax" => (Sum.elim id id : Ix → Fin r)

variable {p q : Fin r ⊕ Fin r} {i k : Fin r}
include W
theorem unit_matrix (i : Fin r) : F.L (F.axis i) = R.block i := by
  rw [SplitMatrices.axis,W.grade]
  unfold PairedLines.grade
  simp [Pi.single_apply,apply_ite Complex.ofReal,ite_smul]

theorem normal_matrix (hd : i ≠ k)
    (h : ax p = i ∧ ax q = k ∨ ax p = k ∧ ax q = i) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      F.L (F.H (normal p q)) =
        s • ((signs p q i:ℂ) • R.block i - (signs p q k:ℂ) • R.block k) := by
  have he : ax p ≠ ax q := by grind
  rw [F.H_normal,map_sub,map_smul,map_smul,W.unit_matrix,W.unit_matrix]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨-1,Or.inr rfl,by simp only [signs,ite_true,if_neg he.symm,neg_one_smul,neg_sub]⟩
  exact ⟨1,Or.inl rfl,by simp only [signs,ite_true,if_neg he.symm,one_smul]⟩

#print axioms normal_matrix
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading

import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPlaneLifts

/-! Differential on a reindexed defining frame. -/

noncomputable section
open Module Matrix Langlands.RealCoveringGroups
  Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.RowRotation
open RationalComodule CompactFactor PlaneRotation TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A I J V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module ℂ V]
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)


open SectionSeven.Axes
variable {c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V} {b : Basis I ℂ V}
    {X : (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) → Matrix I I ℂ}


theorem MatrixOn.move (h : MatrixOn c b X) (p : J ≃ I) :
    MatrixOn c (b.reindex p.symm) (fun t ↦ (X t).submatrix p p) := by
  intro t j
  simp only [Basis.reindex_apply,Equiv.symm_symm,submatrix_apply]
  rw [h]
  exact (Equiv.sum_comp p (fun i ↦ X t i (p j) • b i)).symm

theorem MatrixOn.single_column (h : MatrixOn c b X) {j l : I} {a : ℂ} {t}
    (he : ∀ i, X t i j = if i=l then a else 0) :
    infinitesimal c t (b j) = a • b l := by
  rw [h]
  simp [he,ite_smul]

theorem MatrixOn.zero_column (h : MatrixOn c b X) {j : I} {t}
    (he : ∀ i, X t i j = 0) :
    infinitesimal c t (b j) = 0 := by
  rw [h]
  simp [he]

#print axioms MatrixOn.move
end ClassicalFPP.OrdinaryGrading.RowRotation

import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRestrictGrading
import AlgebraicFPP.PlaneBlockDensity
import AlgebraicFPP.PlaneDirectFactor

/-! The Lie projection in a parabolic defined by real eigenspaces. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven LieAlgebra Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]



/-- The Levi projection is projection onto the zero eigenspace of the
specified element, along the positive eigenspaces. -/
structure Graded (N : NormalizedData P M) (H : g) (i : m →ₗ⁅ℂ⁆ g) : Prop where
  inj : Function.Injective i
  levi : i.range = SRV.elementCentralizer H
  par : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra H
  diff : ∀ X : N.parabolicData.parabolic,
    X.val - i (N.parabolicData.projection X) ∈ positiveAdjointSpace H

theorem positive_central {X H : g} (h : X ∈ SRV.elementCentralizer H)
    (h' : X ∈ positiveAdjointSpace H) : X = 0 := by
  have h₀ : X ∈ (ad ℂ g H).eigenspace 0 :=
    Module.End.mem_eigenspace_iff.mpr ((show ⁅H,X⁆ = 0 from h).trans (zero_smul ℂ X).symm)
  apply Submodule.disjoint_def.mp ((ad ℂ g H).eigenspaces_iSupIndep 0) X h₀
  refine (show positiveAdjointSpace H ≤ _ from ?_) h'
  refine iSup_le fun z ↦ iSup_le fun hz ↦ le_iSup_of_le z (le_iSup_of_le ?_ le_rfl)
  rintro rfl
  exact (lt_irrefl (0:ℝ)) hz

namespace Graded
variable {N : NormalizedData P M} {H : g} {i : m →ₗ⁅ℂ⁆ g}
    (T : Graded N H i)
include T

theorem central (X : m) : ⁅H,i X⁆ = 0 :=
  show i X ∈ SRV.elementCentralizer H by rw [←T.levi];exact ⟨X,rfl⟩

theorem agreement (X : N.parabolicData.parabolic) (Y : g)
    (hy : ⁅H,Y⁆ = 0) (hd : X.val - Y ∈ positiveAdjointSpace H) :
    i (N.parabolicData.projection X) = Y := by
  apply sub_eq_zero.mp
  apply positive_central (H := H)
  · change ⁅H,i _ - Y⁆ = 0
    rw [lie_sub,T.central,hy,sub_self]
  have h := (positiveAdjointSpace H).sub_mem hd (T.diff X)
  rwa [sub_sub_sub_cancel_left] at h

omit T in
theorem at_zero {Z : g} (hz : ⁅H,Z⁆ = 0) : Z ∈ nonnegativeAdjointSubalgebra H := by
  apply Submodule.mem_iSup_of_mem ⟨0,le_rfl⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅H,Z⁆ = ((0:ℝ):ℂ) • Z
  rw [hz,Complex.ofReal_zero,zero_smul]

theorem onto : Function.Surjective N.parabolicData.projection := by
  intro X
  have h : i X ∈ N.parabolicData.parabolic := by
    rw [T.par];exact at_zero (T.central X)
  refine ⟨⟨i X,h⟩,T.inj (T.agreement _ _ (T.central _) ?_)⟩
  exact (show i X - i X ∈ positiveAdjointSpace H by rw [sub_self]; exact Submodule.zero_mem _)

#print axioms onto
end Graded
end ClassicalFPP.OrdinaryGrading

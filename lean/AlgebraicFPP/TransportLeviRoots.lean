import SharedGK.Modules.Basic
import AlgebraicFPP.TransportRootSums
import AlgebraicFPP.Symplectic.CoordinateParabolic

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open RationalComodule SectionFour SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I J g h : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing I] [HopfAlgebra ℂ I] [CommRing J] [HopfAlgebra ℂ J]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {P : CartanPair A g}
  {S : CartanPair B h}
  {R : ProperThetaStableParabolic P I}
  {U : ProperThetaStableParabolic S J}


namespace ParabolicCoordinates

variable (t : CartanTransport U.C.h R.C.h)
  (hp : t.Positive U.C.positiveElement R.C.positiveElement) (hg : t.e U.grading = R.grading)

include hg

theorem roots_grading (α : U.C.h.root) :
    (t.roots α).val R.grading = α.val U.grading := by
  rw [← hg,t.roots_eval]

theorem transport_rhoU : t.dualEquiv U.rhoU = R.rhoU := by
  apply t.halfSum (fun α ↦ 0 < (α.val U.grading).re) (fun α ↦ 0 < (α.val R.grading).re)
  intro α
  rw [roots_grading t hg]

include hp in
theorem transport_rhoL : t.dualEquiv U.rhoL = R.rhoL := by
  unfold ProperThetaStableParabolic.rhoL
  rw [map_smul,map_sum]
  congr 1
  simp only [Finset.sum_filter]
  refine Fintype.sum_equiv t.roots _ _ ?_
  intro α
  rw [roots_grading t hg, PositiveCartan.transport_positive t hp]
  have he : R.C.rootSystem.root (t.roots α) = t.dualEquiv (U.C.rootSystem.root α) :=
    t.roots_dual α
  rw [he]

/-- Preservation of the weakly good inequalities on the entire radical. -/
theorem transport_shiftedPairing (ξ : Module.Dual ℂ R.C.h)
    (hw : ∀ β, 0 ≤ R.shiftedPairing ξ β) :
    ∀ α, 0 ≤ U.shiftedPairing (t.dualEquiv.symm ξ) α := by
  intro α
  have hβ : 0 < ((t.roots α.val).val R.grading).re := by
    rw [roots_grading t hg]
    exact α.property
  have h := hw ⟨t.roots α.val,hβ⟩
  change 0 ≤ ((ξ + R.rhoU) (R.C.rootSystem.coroot (t.roots α.val))).re at h
  have he : ξ + R.rhoU = t.dualEquiv (t.dualEquiv.symm ξ + U.rhoU) := by
    rw [map_add,LinearEquiv.apply_symm_apply,transport_rhoU t hg]
  rw [he,t.roots_coroot,t.dualEquiv_apply] at h
  exact h

end ParabolicCoordinates
end ClassicalFPP

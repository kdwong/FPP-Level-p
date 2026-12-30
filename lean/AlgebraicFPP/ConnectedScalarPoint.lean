import SharedGK.Modules.Basic
import ClassicalFPP.ConnectedLieSubspaces

noncomputable section
open LieAlgebra LieModule
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
  (X : Representations.{0} P)

/-- A compact point with trivial adjoint action acts by the same scalar
on the simple module as on any of its nonzero eigenvectors. -/
theorem scalar_of_adjoint_fixed (hk : ∀ t : A, t*t = t → t = 0 ∨ t = 1)
    (hi : X.IsIrreducible) (z : A →ₐ[ℂ] ℂ) (hz : ∀ Y, atPoint z P.adjoint Y = Y)
    (s : ℂ) (v : X.V) (hv : v ≠ 0) (he : atPoint z X.coaction v = s • v) :
    ∀ w, atPoint z X.coaction w = s • w := by
  letI : LieRingModule g X.V := LieRingModule.compLieHom X.V X.action
  letI : LieModule ℂ g X.V := LieModule.compLieHom X.V X.action
  letI : LieModule.IsIrreducible ℂ g X.V := X.lieIrreducible_of_connected R.separates hk hi
  have comm (Y : g) (w : X.V) : atPoint z X.coaction (X.action Y w) =
      X.action Y (atPoint z X.coaction w) := by
    obtain ⟨k,rfl⟩ := R.point_surjective z
    have hf : R.pair.adjoint k Y = Y := (LinearMap.congr_fun (R.adjoint k) Y).symm.trans (hz Y)
    rw [← R.action_apply,← R.action_apply,X.action_coaction]
    exact (X.isGK.2.1 k Y w).trans (by rw [hf])
  let S : LieSubmodule ℂ g X.V :=
    { toSubmodule := Module.End.eigenspace (atPoint z X.coaction) s
      lie_mem := by
        intro y w hw
        have h := Module.End.mem_eigenspace_iff.mp hw
        apply Module.End.mem_eigenspace_iff.mpr
        change atPoint z X.coaction (X.action y w) = s • X.action y w
        rw [comm,h,map_smul] }
  have ht : S = ⊤ := by
    refine (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left fun h ↦ hv ?_
    have hm : v ∈ S := Module.End.mem_eigenspace_iff.mpr he
    rw [h] at hm
    exact hm
  intro w
  have hm : w ∈ S := by rw [ht]; exact LieSubmodule.mem_top _
  exact Module.End.mem_eigenspace_iff.mp hm

end ClassicalFPP.Representations

import ClassicalFPP.PairTensor
import ClassicalFPP.WeaklyGoodRealization

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]

/-- A compact-fixed central element acts by its eigenvalue on an irreducible joint module. -/
theorem central_action_eq_of_eigenvector (X : Representations.{u} P) (hX : X.IsIrreducible)
    (hB : AlgebraicPointsSeparate B) (z : g)
    (hz : ∀ Y : g, ⁅z, Y⁆ = 0)
    (hfix : ∀ p : B →ₐ[ℂ] ℂ, atPoint p P.adjoint z = z)
    (a : ℂ) (v : X.V) (hv : v ≠ 0) (heig : X.action z v = a • v) :
    ∀ w : X.V, X.action z w = a • w := by
  let S := (X.action z).eigenspace a
  have hpoint (p : B →ₐ[ℂ] ℂ) (w : X.V) (hw : w ∈ S) :
      atPoint p X.coaction w ∈ S := by
    have hw' := Module.End.mem_eigenspace_iff.mp hw
    apply Module.End.mem_eigenspace_iff.mpr
    have he := X.atPoint_action p z w
    rw [hfix p] at he
    exact he.symm.trans (by rw [hw', map_smul])
  letI := X.coaction
  let R := subcomoduleOfAlgebraicPoints hB X.coaction S hpoint
  have hstable (Y : g) (w : X.V) (hw : w ∈ R) : X.action Y w ∈ R := by
    have hw' : X.action z w = a • w := Module.End.mem_eigenspace_iff.mp hw
    apply Module.End.mem_eigenspace_iff.mpr
    have he := congrArg (fun f : Module.End ℂ X.V ↦ f w) (X.action.map_lie z Y)
    rw [hz Y, map_zero] at he
    change 0 = X.action z (X.action Y w) - X.action Y (X.action z w) at he
    exact (sub_eq_zero.mp he.symm).trans (by rw [hw', map_smul])
  have hvR : v ∈ R := Module.End.mem_eigenspace_iff.mpr heig
  have hne : R ≠ ⊥ := fun h ↦ hv (TauCeti.Subcomodule.mem_bot.mp (h ▸ hvR))
  have htop : R = ⊤ := (hX.2 R hstable).resolve_left hne
  intro w
  have hw : w ∈ R := by rw [htop]; trivial
  exact Module.End.mem_eigenspace_iff.mp hw

end ClassicalFPP.SectionFour

import AlgebraicFPP.EnvelopingLineSeparation

/-! A common compact character and equality of annihilators determine the simple pair module. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra RationalComodule
open scoped TensorProduct
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "L₀" => UniversalEnvelopingAlgebra.lift ℂ
local notation "cU" => EnvelopingCoaction.comodule P.adjoint R.preservesBracket
variable (X : Representations.{0} P) (x : X.V)
local notation "act" => UniversalEnvelopingAlgebra.lift ℂ X.action
variable (Y : Representations.{0} P) (y : Y.V)
  (hxy : ∀ p : A →ₐ[ℂ] ℂ, ∃ z : ℂ,
    atPoint p X.coaction x = z • x ∧ atPoint p Y.coaction y = z • y)

include hxy in
theorem lineOrbit_iso (hX : X.IsIrreducible) (hx : x ≠ 0)
    (hY : Y.IsIrreducible) (hy : y ≠ 0)
    (hk : (lineOrbit X x).ker = (lineOrbit Y y).ker) : Nonempty (X ≅ Y) := by
  have hx' := lineOrbit_surjective X x hX hx (fun p ↦ (hxy p).imp fun _ h ↦ h.1)
  have hy' := lineOrbit_surjective Y y hY hy (fun p ↦ (hxy p).imp fun _ h ↦ h.2)
  let e := (lineOrbit X x).quotKerEquivOfSurjective hx'
  let f := ((lineOrbit X x).ker.liftQ (lineOrbit Y y) hk.le).comp e.symm.toLinearMap
  have hf (a : U) : f (lineOrbit X x a) = lineOrbit Y y a := by
    simp only [f,LinearMap.comp_apply,LinearEquiv.coe_coe,e,
      LinearMap.quotKerEquivOfSurjective_symm_apply,Submodule.liftQ_apply]
  have h : X.Intertwines Y f := by
    constructor
    · intro D v
      obtain ⟨a,rfl⟩ := hx' v
      rw [← lineOrbit_lie,hf,hf,lineOrbit_lie]
      rfl
    symm
    apply colinear_of_algebraicPoints R.separates (c := X.coaction) (d := Y.coaction)
    intro p v
    obtain ⟨a,rfl⟩ := hx' v
    obtain ⟨z,hz,hz'⟩ := hxy p
    rw [lineOrbit_atPoint X x p z hz,hf,hf,lineOrbit_atPoint Y y p z hz']
  refine ⟨Representations.isoOfBijective (Representations.ofMap f h) ⟨?_,?_⟩⟩
  · change Function.Injective f
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro v hv
    obtain ⟨a,rfl⟩ := hx' v
    rw [LinearMap.mem_ker,hf] at hv
    exact show a ∈ (lineOrbit X x).ker by rw [hk]; exact hv
  change Function.Surjective f
  intro v
  obtain ⟨a,rfl⟩ := hy' v
  exact ⟨_,hf a⟩

end ClassicalFPP.ABPTV

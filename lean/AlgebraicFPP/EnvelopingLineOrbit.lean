import ClassicalFPP.InvariantEnvelopingMultiplicity

/-! The enveloping orbit of a compact eigenvector of an irreducible algebraic pair module. -/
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

/-- Evaluation of an enveloping operator on a chosen vector. -/
def lineOrbit : U →ₗ[ℂ] X.V :=
  (act).toLinearMap.flip x

theorem lineOrbit_one : lineOrbit X x 1 = x := by
  change act 1 x = x
  rw [map_one]
  rfl

theorem lineOrbit_lie (D : g) (a : U) :
    lineOrbit X x (i₀ D * a) = X.action D (lineOrbit X x a) := by
  change act (i₀ D * a) x = X.action D (act a x)
  rw [map_mul,Module.End.mul_apply,lift_ι_apply]

theorem lineOrbit_atPoint (p : A →ₐ[ℂ] ℂ) (z : ℂ) (hz : atPoint p X.coaction x = z • x)
    (a : U) : atPoint p X.coaction (lineOrbit X x a) =
      lineOrbit X x (z • atPoint p (cU) a) := by
  rw [map_smul]
  change atPoint p X.coaction (act a x) = z • (act (atPoint p (cU) a) x)
  rw [X.atPoint_envelopingAction R.preservesBracket,hz,map_smul]

theorem lineOrbit_image (hX : X.IsIrreducible)
    (Q : Submodule ℂ (U)) (hQ : ∀ p : A →ₐ[ℂ] ℂ, ∃ z : ℂ,
      atPoint p X.coaction x = z • x ∧ ∀ a ∈ Q, z • atPoint p (cU) a ∈ Q)
    (hQ' : ∀ (D : g) (a : U), a ∈ Q → i₀ D * a ∈ Q)
    (a : U) (ha : a ∈ Q) (hn : lineOrbit X x a ≠ 0) :
    Q.map (lineOrbit X x) = ⊤ := by
  letI := X.coaction
  let S := subcomoduleOfAlgebraicPoints R.separates X.coaction (Q.map (lineOrbit X x)) (by
    rintro p _ ⟨u,hu,rfl⟩
    obtain ⟨z,hz,hp⟩ := hQ p
    exact ⟨_,hp u hu,(lineOrbit_atPoint X x p z hz u).symm⟩)
  have hs : ∀ D v, v ∈ S → X.action D v ∈ S := by
    rintro D _ ⟨u,hu,rfl⟩
    exact ⟨_,hQ' D u hu,lineOrbit_lie X x D u⟩
  rcases hX.2 S hs with h|h
  · have hm : lineOrbit X x a ∈ S.toSubmodule := ⟨a,ha,rfl⟩
    rw [TauCeti.Subcomodule.toSubmodule_eq_bot.mpr h,Submodule.mem_bot] at hm
    exact (hn hm).elim
  exact TauCeti.Subcomodule.toSubmodule_eq_top.mpr h

end ClassicalFPP.ABPTV

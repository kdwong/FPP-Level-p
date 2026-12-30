import AlgebraicFPP.EnvelopingLineOrbit

/-! Separation by an enveloping operator on two copies of the same compact character. -/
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

theorem lineOrbit_surjective (hX : X.IsIrreducible) (hx : x ≠ 0)
    (h : ∀ p : A →ₐ[ℂ] ℂ, ∃ z : ℂ, atPoint p X.coaction x = z • x) :
    Function.Surjective (lineOrbit X x) := by
  apply LinearMap.range_eq_top.mp
  rw [← Submodule.map_top]
  refine lineOrbit_image X x hX ⊤ ?_ (by intros; trivial) 1 (by trivial) (by rwa [lineOrbit_one])
  intro p
  obtain ⟨z,hz⟩ := h p
  exact ⟨z,hz,fun _ _ ↦ Submodule.mem_top⟩

variable (Y : Representations.{0} P) (y : Y.V)
  (hxy : ∀ p : A →ₐ[ℂ] ℂ, ∃ z : ℂ,
    atPoint p X.coaction x = z • x ∧ atPoint p Y.coaction y = z • y)

include hxy in
theorem lineOrbit_ker_le (hX : X.IsIrreducible)
    (h : ¬∃ a, lineOrbit X x a = x ∧ lineOrbit Y y a = 0) :
    (lineOrbit Y y).ker ≤ (lineOrbit X x).ker := by
  intro a ha
  rw [LinearMap.mem_ker]
  by_contra hn
  have hQ : (lineOrbit Y y).ker.map (lineOrbit X x) = ⊤ := by
    refine lineOrbit_image X x hX _ ?_ ?_ a ha hn
    · intro p
      obtain ⟨z,hz,hz'⟩ := hxy p
      refine ⟨z,hz,?_⟩
      intro u hu
      rw [LinearMap.mem_ker] at hu ⊢
      rw [← lineOrbit_atPoint Y y p z hz',hu,map_zero]
    intro D u hu
    rw [LinearMap.mem_ker] at hu ⊢
    rw [lineOrbit_lie,hu,map_zero]
  obtain ⟨b,hb,hb'⟩ := show x ∈ (lineOrbit Y y).ker.map (lineOrbit X x) by
    rw [hQ]; trivial
  exact h ⟨b,hb',hb⟩

end ClassicalFPP.ABPTV

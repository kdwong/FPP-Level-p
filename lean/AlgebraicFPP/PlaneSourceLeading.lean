import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePolarizedAction
import ClassicalFPP.RationalPoints
import ClassicalFPP.RationalTangent

/-! Identification of the residual action on the joint highest eigenspace. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
variable {r : ℕ} {l : Fin r → ℕ}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {L M V X R : Type} [AddCommGroup L] [Module ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup R] [Module ℂ R]
  {A G : Type} [Fintype A] [Group G]
  {F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r A} {θ : ℂ} {δ : Representation ℂ G R}
  {u : V} {b : V →ₗ[ℂ] X →ₗ[ℂ] M} {H : Fin r → End ℂ V}
  {c : TauCeti.Comodule ℂ B M} {d : TauCeti.Comodule ℂ B L}


namespace PlaneFibre
variable (U : EvenRow l u) (hθ : θ * θ = -1) (hl : ∀ i, 2 ≤ l i)
    (ht : U.HasTorus H)
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ R]
    (hdim : finrank ℂ R * 2 ^ r = finrank ℂ X)
    (T : PlaneFibre l u F e θ δ b H c d)



local notation "W" => polarization F e (fun _ ↦ θ) Finset.univ
local notation "E" => TensorProduct.lift b


variable {G₁ : Type} [Group G₁] (β : Representation ℂ G₁ R) [IsIrreducible β]
    (hs : Function.Bijective (TensorProduct.lift b))
    (g : letI := c; letI := d; Hom ℂ B M L)
    (hg : letI := c; letI := d; g ≠ 0)
    (hβ : ∀ a, ∃ k : B →ₐ[ℂ] ℂ,
      (∀ i v, rowAction c (T.rotation i) (atPoint k c v) =
        atPoint k c (rowAction c (T.rotation i) v)) ∧
      ∀ z, T.pr 1 0 (atPoint k d z) = β a (T.pr 1 0 z))


include ht hl hθ hs hg in
theorem has_leading :
    ∃ x : W, T.pr 1 0 (g (b u x.val)) ≠ 0 := by
  let _ := c
  let _ := d
  let p := LinearMap.toSpanSingleton ℂ (Hom ℂ B M L) g
  have hp : Function.Injective p := by
    intro a b hab
    have hn : g.toLinearMap ≠ 0 := fun e ↦ hg (Hom.ext (fun v ↦ LinearMap.congr_fun e v))
    exact smul_left_injective ℂ hn (show a • g.toLinearMap = b • g.toLinearMap from
      congrArg (fun k : Hom ℂ B M L ↦ k.toLinearMap) hab)
  let U₁ := T.on_copies (Y := ℂ) U ht hs.2 p hp
  obtain ⟨x,hx,hne⟩ := U₁.highest_detects hθ hl (one_ne_zero : (1:ℂ) ≠ 0)
  change T.pr 1 0 (((1:ℂ) • g) (b u x)) ≠ 0 at hne
  rw [one_smul] at hne
  exact ⟨⟨x,hx⟩,hne⟩

#print axioms has_leading
end PlaneFibre
end ClassicalFPP.SectionSeven

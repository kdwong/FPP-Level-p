import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRootDetection
import AlgebraicFPP.SpinCompactCocycle

/-! Detection under composition, induction and transport of compact multiplicities. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]


namespace PlaneInduction
open TauCeti.Comodule
variable {W W' : Representations.{0} A₀} {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (c : TauCeti.Comodule ℂ A Y) (R : W ⟶ W')

variable {W₁ W₂ : Representations.{0} A₀} {c R}

theorem Detects.transport (h : Detects c R)
    (e : W₁ ≅ W) (f : W' ≅ W₂) :
    Detects c (e.hom ≫ R ≫ f.hom) := by
  let _ := c
  let _ := W₁.coaction
  let _ := W.coaction
  let _ := W₂.coaction
  intro p hp v
  have hi (z : W'.V) : linearMap f.inv (linearMap f.hom z) = z :=
    LinearMap.congr_fun (congrArg linearMap f.hom_inv_id) z
  let q := (toComoduleHom (morphism_intertwines e.hom)).comp p
  have hq (v) : linearMap R (q v) = 0 :=
    (hi _).symm.trans ((congrArg (linearMap f.inv) (hp v)).trans (map_zero _))
  have hh := h q hq v
  exact (LinearMap.congr_fun (congrArg linearMap e.hom_inv_id) (p v)).symm.trans
    ((congrArg (linearMap e.inv) hh).trans (map_zero _))

variable {K : Type} [Group K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)

include hκ in
theorem Detects.multiplicity (h : Detects c R) :
    Function.Injective (compactMultiplicityMap κ ((pointRepresentation c).comp κ) R) := by
  let _ := c
  let _ := W.coaction
  let _ := W'.coaction
  intro p q e
  let p₀ := (restrictionHomEquiv κ hκ c W.coaction).symm (p-q)
  have hp (v : Y) : linearMap R (p₀ v) = 0 := by
    change linearMap R (p v - q v) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun f ↦ f v) e
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  exact sub_eq_zero.mp (h p₀ hp v)

open SignedOrder

include hκ in
theorem transition {r : ℕ} {S : Ray → Grade r → Representations.{0} A₀}
    {t : Ray} {a b : Grade r} (c : TauCeti.Comodule ℂ A Y)
    (C : CompactCoordinates κ ((pointRepresentation c).comp κ) S)
    (f : S t a ⟶ S t b) (h : Detects c f) :
    Function.Injective (C.transition (a := a) (b := b) (t := t) f) :=
  (C.identify t b).injective.comp ((h.multiplicity κ hκ).comp (C.identify t a).symm.injective)

#print axioms Detects.transport
#print axioms transition
end PlaneInduction
end ClassicalFPP.SectionSeven

import AlgebraicFPP.Symplectic.IntertwiningFinite
import ClassicalFPP.RationalPointSeparation
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-! Admissibility for rational actions tested on the complex points. -/

noncomputable section

open ClassicalFPP.RationalComodule
open Module
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactMultiplicity

variable {B V W : Type} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A colinear map intertwines every point of the compact group. -/
def toPointMaps (c : TauCeti.Comodule ℂ B V) (d : TauCeti.Comodule ℂ B W) :
    let _ := c
    let _ := d
    TauCeti.Comodule.Hom ℂ B V W →ₗ[ℂ]
      maps (fun p ↦ atPoint p c) (fun p ↦ atPoint p d) := by
  let _ := c
  let _ := d
  exact
    { toFun := fun f ↦ ⟨f.toLinearMap, fun p v ↦ (atPoint_natural p _ f.map_coact v).symm⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Finite rational multiplicities imply finite-dimensional spaces of
intertwiners even for test spaces given only as actions of the complex points. -/
theorem of_comodule (hB : AlgebraicPointsSeparate B)
    (d : TauCeti.Comodule ℂ B W)
    (hd : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (c : TauCeti.Comodule ℂ B V), letI := c; letI := d
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B V W)) :
    Admissible (fun p ↦ atPoint p d) := by
  apply admissible_of_invariant
  intro S _ hS
  let _ := d
  let T := subcomoduleOfAlgebraicPoints hB d S hS
  let c : TauCeti.Comodule ℂ B S := T.instComodule
  let _ := c
  let := hd S c
  have he : restriction (fun p ↦ atPoint p d) S hS = fun p ↦ atPoint p c := by
    funext p
    apply LinearMap.ext
    intro v
    exact Subtype.ext (atPoint_natural p T.subtype.toLinearMap T.subtype.map_coact v)
  rw [he]
  refine Module.Finite.of_surjective (toPointMaps c d) ?_
  intro f
  exact ⟨⟨f.val, colinear_of_algebraicPoints hB (c := c) (d := d) f.val f.property⟩, rfl⟩

/-- Finite multiplicities for point actions imply finite rational multiplicities. -/
theorem comodule_of_admissible (d : TauCeti.Comodule ℂ B W)
    (h : Admissible (fun p ↦ atPoint p d)) [FiniteDimensional ℂ V]
    (c : TauCeti.Comodule ℂ B V) :
    let _ := c
    let _ := d
    Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B V W) := by
  let _ := c
  let _ := d
  let := h V (fun p ↦ atPoint p c)
  refine Module.Finite.of_injective (toPointMaps c d) ?_
  intro f g he
  exact TauCeti.Comodule.Hom.ext fun x ↦ LinearMap.congr_fun (congrArg Subtype.val he) x

end ClassicalFPP.CompactMultiplicity

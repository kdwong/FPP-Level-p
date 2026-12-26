import ClassicalFPP.RationalFirstLevel
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Finiteness of rational intertwiners between finite-dimensional coefficients. -/

noncomputable section
open TauCeti.Comodule
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP.RationalComodule

/-- Rational intertwiners form a finite-dimensional space whenever both
underlying coefficient spaces are finite-dimensional. -/
theorem hom_finite
    {A V W : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommMonoid V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommMonoid W] [Module ℂ W] [Module.Finite ℂ W]
    (c : TauCeti.Comodule ℂ A V) (d : TauCeti.Comodule ℂ A W) :
    letI := c
    letI := d
    Module.Finite ℂ (Hom ℂ A V W) := by
  letI := c
  letI := d
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  let J : Hom ℂ A V W →ₗ[ℂ] (V →ₗ[ℂ] W) :=
    { toFun := Hom.toLinearMap
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact Module.Finite.of_injective J Hom.toLinearMap_injective

end ClassicalFPP.RationalComodule

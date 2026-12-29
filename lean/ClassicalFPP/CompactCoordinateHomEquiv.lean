import SharedGK.Modules.Basic
import ClassicalFPP.ComoduleHomCongr
import ClassicalFPP.RationalComoduleProduct

noncomputable section

open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

universe u

variable {B V : Type u} [CommRing B] [Bialgebra ℂ B] [AddCommGroup V] [Module ℂ V]

/-- Transport of the coordinate module along the canonical linear equivalence
identifies its multiplicity space in either universe. -/
def compactCoordinateHomEquiv {m : ℕ} (c : TauCeti.Comodule ℂ B (Fin m → ℂ))
    (d : TauCeti.Comodule ℂ B V) :
    letI := c
    letI := d
    letI := transport c (ULift.moduleEquiv : ULift.{u} (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ))
    Hom ℂ B (ULift.{u} (Fin m → ℂ)) V ≃ₗ[ℂ] Hom ℂ B (Fin m → ℂ) V := by
  let e : ULift.{u} (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) := ULift.moduleEquiv
  letI := c
  letI := d
  letI := transport c e
  exact linearEquivComoduleHomCongr e (LinearEquiv.refl ℂ V)
    (transportHom c e).map_coact (Hom.id ℂ B V).map_coact

end ClassicalFPP.RationalComodule

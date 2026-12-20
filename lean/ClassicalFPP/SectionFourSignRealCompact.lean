import ClassicalFPP.SectionFourOriginalCompactRealPoints
import ClassicalFPP.ComplexPointHom
import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.ProductRationalIsotypic

/-! Compact multiplicities and isotypic spaces at the original real points. -/

noncomputable section

open WithConv Representation
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "Kc" => WithConv (A →ₐ[ℂ] ℂ)
local notation "ε" => complexPointHom A₀

variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

private theorem compactOriginalRealPoints_separating_hom :
    SeparatingPointFamily (fun p ↦ (ε p).ofConv) := by
  intro a b h
  exact compactOriginalRealPoints_separating n a b fun p ↦ h (WithConv.toConv p)

/-- The compact multiplicity of a rational type is preserved on the real
points of the original compact group. -/
theorem originalRealCompact_finrankHom_eq
    (c : TauCeti.Comodule ℂ A U) (d : TauCeti.Comodule ℂ A V) :
    letI := c
    letI := d
    Module.finrank ℂ (IntertwiningMap ((pointRepresentation c).comp ε)
      ((pointRepresentation d).comp ε)) = Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A U V) :=
  (restrictionHomEquiv ε (compactOriginalRealPoints_separating_hom n) c d).finrank_eq.symm

/-- The isotypic subspace defined using all algebraic points equals the
isotypic subspace defined using the original real compact group. -/
theorem originalRealCompact_isotypic_eq
    (c : TauCeti.Comodule ℂ A U) (d : TauCeti.Comodule ℂ A V) :
    ClassicalFPP.isotypic (K := WithConv (A₀ →ₐ[ℝ] ℝ))
      ((pointRepresentation (B := A) c).comp ε) ((pointRepresentation (B := A) d).comp ε) =
      ClassicalFPP.isotypic (K := Kc) (pointRepresentation (B := A) c) (pointRepresentation (B := A) d) := by
  have hA : SeparatingPointFamily (fun p : Kc ↦ p.ofConv) := by
    intro a b h
    exact compactOriginalRealPoints_separating_hom n a b (fun p ↦ h (ε p))
  have h := restriction_isotypic (B := A) (K := Kc) (MonoidHom.id Kc) hA c d
  rw [MonoidHom.comp_id, MonoidHom.comp_id] at h
  exact (restriction_isotypic ε (compactOriginalRealPoints_separating_hom n) c d).trans h.symm

/-- Restriction to the original real compact group preserves the full
isotypic spaces of the noncompact tangent tensor with a compact type. -/
theorem originalRealCompact_tensor_isotypic_eq
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ A U) (d : TauCeti.Comodule ℂ A V) (t : TauCeti.Comodule ℂ A W) :
    ClassicalFPP.isotypic (K := WithConv (A₀ →ₐ[ℝ] ℝ)) ((pointRepresentation t).comp ε)
      (Representation.tprod ((pointRepresentation c).comp ε) ((pointRepresentation d).comp ε)) =
    ClassicalFPP.isotypic (K := Kc) (pointRepresentation t)
      ((pointRepresentation c).tprod (pointRepresentation d)) := by
  let _ := c
  let _ := d
  let cd := TauCeti.Comodule.tensor ℂ A U V
  have h := originalRealCompact_isotypic_eq n t cd
  have hreal := pointRepresentation_tensor (B := A) ε c d
  have halg := pointRepresentation_tensor (B := A) (K := Kc) (MonoidHom.id Kc) c d
  simp only [MonoidHom.comp_id] at halg
  rw [hreal, halg] at h
  exact h

end ClassicalFPP.SectionFour

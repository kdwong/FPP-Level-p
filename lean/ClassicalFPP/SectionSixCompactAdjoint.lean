import ClassicalFPP.RegularHomTranslation
import ClassicalFPP.SectionSixReferenceForm

/-! Conjugate inverse and adjunction for a compact rational representation. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open ClassicalFPP.RationalComodule

open scoped ComplexConjugate
open TauCeti.Comodule
variable {K C V : Type} [Group K] [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V]
  (κ : K →* WithConv (C →ₐ[ℂ] ℂ))
  (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
  (γ : CoordinateConjugation C) (hfixed : ∀ k, γ.point (κ k) = κ k)

include hsep hfixed in
/-- The adjoint identity on compact real points extends to the
complex group by equality of its regular matrix coefficients. -/
theorem compact_point_adjoint (c : TauCeti.Comodule ℂ C V)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : H.IsSymm)
    (hi : ∀ k x y, H (pointRepresentation c (κ k) x) (pointRepresentation c (κ k) y) = H x y)
    (p : WithConv (C →ₐ[ℂ] ℂ)) (x y : V) :
    H (pointRepresentation c (γ.point p) x) y = H x (pointRepresentation c p⁻¹ y) := by
  let _ := c
  let a := γ.equiv (matrixCoefficient (C := C) (H y) x)
  let b := HopfAlgebra.antipode ℂ (matrixCoefficient (C := C) (H x) y)
  have ha (q : WithConv (C →ₐ[ℂ] ℂ)) :
      q.ofConv a = H (pointRepresentation c (γ.point q) x) y := by
    have h := matrixCoefficient_atPoint c (γ.point q) (H y) x
    change conj (q.ofConv a) = H y (pointRepresentation c (γ.point q) x) at h
    exact (Complex.conj_conj _).symm.trans ((congrArg conj h).trans (hs.eq _ _))
  have hb (q : WithConv (C →ₐ[ℂ] ℂ)) :
      q.ofConv b = H x (pointRepresentation c q⁻¹ y) :=
    matrixCoefficient_atPoint c q⁻¹ (H x) y
  have he : a = b := by
    apply hsep
    intro k
    rw [ha, hb, hfixed]
    have h := hi k x (pointRepresentation c (κ k)⁻¹ y)
    rw [Representation.self_inv_apply] at h
    exact h
  rw [← ha, ← hb, he]

end ClassicalFPP.SectionSix

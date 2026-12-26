import ClassicalFPP.SectionFourOriginalProductHighestFactors

/-! Transport of compact type occurrence through tensor equivalences. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

/-- A bijective rational morphism in the second tensor factor preserves
and reflects occurrence of every compact type. -/
theorem compactType_occurs_tensor_bijective_right_iff
    {A U V W : Type*} [CommRing A] [HopfAlgebra ℝ A]
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (c : RationalRepresentation A U)
    (d : RationalRepresentation A V)
    (e : RationalRepresentation A W)
    (F : letI := d; letI := e; Hom ℂ (ℂ ⊗[ℝ] A) V W)
    (hF : Function.Bijective F) (τ : CompactType A) :
    letI := c
    letI := d
    letI := e
    τ.Occurs (TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) U V) ↔
      τ.Occurs (TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) U W) := by
  letI := c
  letI := d
  letI := e
  let c₁ := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) U V
  let c₂ := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) U W
  let G := Hom.tensorMap (Hom.id ℂ (ℂ ⊗[ℝ] A) U) F
  have hG : Function.Bijective G := by
    change Function.Bijective G.toLinearMap
    rw [Hom.tensorMap_toLinearMap]
    exact (TensorProduct.congr (LinearEquiv.refl ℂ U)
      (LinearEquiv.ofBijective F.toLinearMap hF)).bijective
  exact SectionFour.compactType_occurs_bijective_rationalHom_iff c₁ c₂ G hG τ

/-- A bijective rational morphism in the first tensor factor preserves
and reflects occurrence of every compact type. -/
theorem compactType_occurs_tensor_bijective_left_iff
    {A U V X : Type*} [CommRing A] [HopfAlgebra ℝ A]
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X]
    (c : RationalRepresentation A U)
    (d : RationalRepresentation A V)
    (r : RationalRepresentation A X)
    (F : letI := c; letI := d; Hom ℂ (ℂ ⊗[ℝ] A) U V)
    (hF : Function.Bijective F) (τ : CompactType A) :
    letI := c
    letI := d
    letI := r
    τ.Occurs (TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) U X) ↔
      τ.Occurs (TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) V X) := by
  letI := c
  letI := d
  letI := r
  let c₁ := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) U X
  let c₂ := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) V X
  let G := Hom.tensorMap F (Hom.id ℂ (ℂ ⊗[ℝ] A) X)
  have hG : Function.Bijective G := by
    change Function.Bijective G.toLinearMap
    rw [Hom.tensorMap_toLinearMap]
    exact (TensorProduct.congr
      (LinearEquiv.ofBijective F.toLinearMap hF)
      (LinearEquiv.refl ℂ X)).bijective
  exact SectionFour.compactType_occurs_bijective_rationalHom_iff c₁ c₂ G hG τ

end ClassicalFPP

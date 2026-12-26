import ClassicalFPP.ProductNoncompactRepresentation

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

@[instance_reducible] private def pushCoaction {C D V : Type*}
    [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ C V) (f : C →ₐc[ℂ] D) :
    TauCeti.Comodule ℂ D V :=
  letI := d
  Corestrict (M := V) f.toCoalgHom

section Axes

variable {C₁ C₂ C V₁ V₂ : Type*}
  [CommRing C₁] [HopfAlgebra ℂ C₁] [CommRing C₂] [HopfAlgebra ℂ C₂]
  [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (d₁ : TauCeti.Comodule ℂ C₁ V₁) (d₂ : TauCeti.Comodule ℂ C₂ V₂)

private def leftAxisHom (S : letI := d₁; TauCeti.Subcomodule ℂ C₁ V₁)
    (f₁ : C₁ →ₐc[ℂ] C) (f₂ : C₂ →ₐc[ℂ] C) :
    letI := d₁; letI := S.instComodule
    letI := pushCoaction (D := C) S.instComodule f₁
    letI := product (pushCoaction (D := C) d₁ f₁) (pushCoaction (D := C) d₂ f₂)
    Hom ℂ C S (V₁ × V₂) := by
  let _ := d₁
  let _ := S.instComodule
  let a := pushCoaction (D := C) d₁ f₁
  let b := pushCoaction (D := C) d₂ f₂
  let _ := a
  let _ := b
  let _ := pushCoaction (D := C) S.instComodule f₁
  exact productLift a b (corestrictHom f₁.toCoalgHom (TauCeti.Subcomodule.subtype S)) 0

private def rightAxisHom (S : letI := d₂; TauCeti.Subcomodule ℂ C₂ V₂)
    (f₁ : C₁ →ₐc[ℂ] C) (f₂ : C₂ →ₐc[ℂ] C) :
    letI := d₂; letI := S.instComodule
    letI := pushCoaction (D := C) S.instComodule f₂
    letI := product (pushCoaction (D := C) d₁ f₁) (pushCoaction (D := C) d₂ f₂)
    Hom ℂ C S (V₁ × V₂) := by
  let _ := d₂
  let _ := S.instComodule
  let a := pushCoaction (D := C) d₁ f₁
  let b := pushCoaction (D := C) d₂ f₂
  let _ := a
  let _ := b
  let _ := pushCoaction (D := C) S.instComodule f₂
  exact productLift a b 0 (corestrictHom f₂.toCoalgHom (TauCeti.Subcomodule.subtype S))

end Axes

private def inverseTransportHom {C V W : Type*} [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (d : TauCeti.Comodule ℂ C V) (E : W ≃ₗ[ℂ] V) :
    letI := d; letI := transport d E
    Hom ℂ C V W := by
  let _ := d
  let _ := transport d E
  refine ⟨E.symm.toLinearMap, ?_⟩
  apply LinearMap.ext
  intro v
  change (E.rTensor C).symm (d.coact v) =
    (E.rTensor C).symm (d.coact (E (E.symm v)))
  rw [E.apply_symm_apply]

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  {P : CartanPair A₁ g} {Q : CartanPair A₂ h}
  (D₁ : CompactWeightData P) (D₂ : CompactWeightData Q)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The first noncompact factor embeds rationally into the original product. -/
def productNoncompactInl :
    letI := P.adjoint; letI := D₁.noncompact.instComodule
    letI := Corestrict (M := D₁.noncompact) (productCoordinateInl A₁ A₂).toCoalgHom
    letI := (productCartanPair P Q).adjoint
    letI := (productNoncompactSubcomodule D₁ D₂).instComodule
    Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) D₁.noncompact (productNoncompactSubcomodule D₁ D₂) := by
  let _ := P.adjoint
  let _ := Q.adjoint
  let _ := D₁.noncompact.instComodule
  let _ := Corestrict (M := D₁.noncompact) (productCoordinateInl A₁ A₂).toCoalgHom
  let R := productPairCoordinates P.pairCoordinates Q.pairCoordinates
  let E := productComplexificationLieEquiv g h
  let _ := R.adjoint
  let _ := (productCartanPair P Q).adjoint
  let β := leftAxisHom
    (C₁ := ℂ ⊗[ℝ] A₁) (C₂ := ℂ ⊗[ℝ] A₂) (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (V₁ := ℂ ⊗[ℝ] g) (V₂ := ℂ ⊗[ℝ] h) P.adjoint Q.adjoint D₁.noncompact
    (productCoordinateInl A₁ A₂) (productCoordinateInr A₁ A₂)
  let I := inverseTransportHom (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (V := (ℂ ⊗[ℝ] g) × (ℂ ⊗[ℝ] h)) (W := ℂ ⊗[ℝ] (g × h)) R.adjoint E.toLinearEquiv
  let f := I.comp β
  refine f.codRestrict (productNoncompactSubcomodule D₁ D₂) ?_
  intro x
  change f x ∈ (productNoncompactSubcomodule D₁ D₂).toSubmodule
  rw [productNoncompactSubcomodule_carrier, productNoncompactCarrier]
  change (E (E.symm (x.val, 0))).1 ∈ P.p ∧ (E (E.symm (x.val, 0))).2 ∈ Q.p
  rw [E.apply_symm_apply]
  exact ⟨(le_of_eq D₁.noncompact_carrier) x.property, Q.p.zero_mem⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The second noncompact factor embeds rationally into the original product. -/
def productNoncompactInr :
    letI := Q.adjoint; letI := D₂.noncompact.instComodule
    letI := Corestrict (M := D₂.noncompact) (productCoordinateInr A₁ A₂).toCoalgHom
    letI := (productCartanPair P Q).adjoint
    letI := (productNoncompactSubcomodule D₁ D₂).instComodule
    Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) D₂.noncompact (productNoncompactSubcomodule D₁ D₂) := by
  let _ := P.adjoint
  let _ := Q.adjoint
  let _ := D₂.noncompact.instComodule
  let _ := Corestrict (M := D₂.noncompact) (productCoordinateInr A₁ A₂).toCoalgHom
  let R := productPairCoordinates P.pairCoordinates Q.pairCoordinates
  let E := productComplexificationLieEquiv g h
  let _ := R.adjoint
  let _ := (productCartanPair P Q).adjoint
  let β := rightAxisHom
    (C₁ := ℂ ⊗[ℝ] A₁) (C₂ := ℂ ⊗[ℝ] A₂) (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (V₁ := ℂ ⊗[ℝ] g) (V₂ := ℂ ⊗[ℝ] h) P.adjoint Q.adjoint D₂.noncompact
    (productCoordinateInl A₁ A₂) (productCoordinateInr A₁ A₂)
  let I := inverseTransportHom (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (V := (ℂ ⊗[ℝ] g) × (ℂ ⊗[ℝ] h)) (W := ℂ ⊗[ℝ] (g × h)) R.adjoint E.toLinearEquiv
  let f := I.comp β
  refine f.codRestrict (productNoncompactSubcomodule D₁ D₂) ?_
  intro x
  change f x ∈ (productNoncompactSubcomodule D₁ D₂).toSubmodule
  rw [productNoncompactSubcomodule_carrier, productNoncompactCarrier]
  change (E (E.symm (0, x.val))).1 ∈ P.p ∧ (E (E.symm (0, x.val))).2 ∈ Q.p
  rw [E.apply_symm_apply]
  exact ⟨P.p.zero_mem, (le_of_eq D₂.noncompact_carrier) x.property⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem productNoncompactInl_components (x : D₁.noncompact) :
    productComplexificationLieEquiv g h (productNoncompactInl D₁ D₂ x).val = (x.val, 0) := by
  change productComplexificationLieEquiv g h
    ((productComplexificationLieEquiv g h).symm (x.val, 0)) = (x.val, 0)
  exact (productComplexificationLieEquiv g h).apply_symm_apply (x.val, 0)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem productNoncompactInr_components (x : D₂.noncompact) :
    productComplexificationLieEquiv g h (productNoncompactInr D₁ D₂ x).val = (0, x.val) := by
  change productComplexificationLieEquiv g h
    ((productComplexificationLieEquiv g h).symm (0, x.val)) = (0, x.val)
  exact (productComplexificationLieEquiv g h).apply_symm_apply (0, x.val)

theorem productNoncompactInl_injective : Function.Injective (productNoncompactInl D₁ D₂) := by
  intro x y hxy
  apply Subtype.ext
  have he := congrArg (fun z : productNoncompactSubcomodule D₁ D₂ =>
    (productComplexificationLieEquiv g h z.val).1) hxy
  simpa only [productNoncompactInl_components] using he

theorem productNoncompactInr_injective : Function.Injective (productNoncompactInr D₁ D₂) := by
  intro x y hxy
  apply Subtype.ext
  have he := congrArg (fun z : productNoncompactSubcomodule D₁ D₂ =>
    (productComplexificationLieEquiv g h z.val).2) hxy
  simpa only [productNoncompactInr_components] using he

end ClassicalFPP

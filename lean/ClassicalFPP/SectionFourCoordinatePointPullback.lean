import ClassicalFPP.ComplexPointHom

noncomputable section
open WithConv

namespace ClassicalFPP.SectionFour

private def coordinatePointPullback
    {S R : Type*} [CommRing S] [HopfAlgebra ℂ S]
    [CommRing R] [HopfAlgebra ℂ R] (f : S →ₐc[ℂ] R) :
    WithConv (R →ₐ[ℂ] ℂ) →* WithConv (S →ₐ[ℂ] ℂ) where
  toFun k := toConv (k.ofConv.comp f.toAlgHom)
  map_one' := by
    apply WithConv.ext
    ext x
    change (1 : WithConv (R →ₐ[ℂ] ℂ)) (f x) = (1 : WithConv (S →ₐ[ℂ] ℂ)) x
    rw [AlgHom.convOne_apply, AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply f]
  map_mul' k l := by
    apply WithConv.ofConv_injective
    exact AlgHom.convMul_comp_bialgHom_distrib k l f

/-- Pullback of algebraic points commutes with inversion. -/
theorem coordinatePoint_pullback_inv
    {S R : Type*} [CommRing S] [HopfAlgebra ℂ S]
    [CommRing R] [HopfAlgebra ℂ R] (f : S →ₐc[ℂ] R)
    (k : WithConv (R →ₐ[ℂ] ℂ)) :
    ((toConv (k.ofConv.comp f.toAlgHom))⁻¹).ofConv =
      (k⁻¹).ofConv.comp f.toAlgHom :=
  congrArg WithConv.ofConv (map_inv (coordinatePointPullback f) k).symm

end ClassicalFPP.SectionFour

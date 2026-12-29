import ClassicalFPP.HomAlongCoaction
import ClassicalFPP.ComoduleHomCongr
import ClassicalFPP.RationalComoduleProduct
import SharedGK.Subquotients.Multiplicities

noncomputable section
namespace ClassicalFPP.RationalComodule
open TauCeti.Comodule
set_option autoImplicit false
universe u v
variable {A : Type*} [CommRing A] [HopfAlgebra ℂ A]
  {U : Type*} {U' : Type v} {V W : Type u}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Simultaneous changes of coordinates in the compact type and of
the descriptions of the two coactions preserve injectivity on the
multiplicity space. -/
theorem postcompose_injective_transport
    (a : TauCeti.Comodule ℂ A U) (e : U' ≃ₗ[ℂ] U)
    {a' : TauCeti.Comodule ℂ A U'} {b b' : TauCeti.Comodule ℂ A V}
    {c c' : TauCeti.Comodule ℂ A W}
    (ha : a' = transport a e) (hb : b' = b) (hc : c' = c)
    (q : linearIntertwiners b c)
    (hi : letI := a; letI := b; letI := c
      Function.Injective (postcompose (U := U) q)) :
    letI := a'; letI := b'; letI := c'
    Function.Injective (postcompose (U := U') (homAlongCoaction hb.symm hc.symm q)) := by
  subst a' b' c'
  letI := a
  letI := b
  letI := c
  letI : TauCeti.Comodule ℂ A U' := transport a e
  let t := comoduleInverse e (transportHom a e).map_coact
  intro f g hfg
  have h : f.comp t = g.comp t := by
    apply hi
    exact Hom.ext fun u ↦ DFunLike.congr_fun hfg (t u)
  apply Hom.ext
  intro v
  have hh := DFunLike.congr_fun h (e v)
  change f (e.symm (e v)) = g (e.symm (e v)) at hh
  simpa only [e.symm_apply_apply] using hh

end ClassicalFPP.RationalComodule

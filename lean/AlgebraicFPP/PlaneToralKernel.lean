import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEigenvalueOne
import AlgebraicFPP.PlaneAmbientRestriction
import ClassicalFPP.RationalInvariantHom

/-! A kernel element acting by a scalar on a representation is detected
on a regular subgroup on which the coordinate projection is closed. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 490000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule TauCeti.Comodule WithConv CompactFactor SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionFour
variable {A B C : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hs : AlgebraicPointsSeparate A) (hc : ∀ a : A, a*a = a → a = 0 ∨ a = 1)
  (r : A →ₐc[ℂ] B) (hr : Regular r) (hb : AlgebraicPointsSeparate B)
  (hB : IsLinearlyReductive.{0} B)
  (w : C →ₐc[ℂ] A) (hw : Function.Surjective (r.comp w))
  {p : WithConv (A →ₐ[ℂ] ℂ)}
  (hw₀ : p.ofConv.comp w.toAlgHom = (1 : WithConv (C →ₐ[ℂ] ℂ)).ofConv)


variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (c : TauCeti.Comodule ℂ A V)

include hs hc hr hb hB hw hw₀ in
theorem kernel_scalar_eq_one {z : ℂ} (hp : ∀ v, atPoint p.ofConv c v = z • v) :
    z = 1 := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let d := corestrictRationalComodule r.toCoalgHom c
  obtain ⟨n,e,f,y,hy⟩ := exists_finite_restriction_preimage (r.comp w).toCoalgHom hw hb hB d v
  let _ := d
  let _ := e
  let g := corestrictRationalComodule w.toCoalgHom e
  let g' := corestrictRationalComodule (r.comp w).toCoalgHom e
  let _ := g'
  have hn : f.toLinearMap ≠ 0 := by
    intro he
    exact hv (hy.symm.trans (LinearMap.congr_fun he y))
  have hi (q : B →ₐ[ℂ] ℂ) :
      atPoint (q.comp r.toAlgHom) (homComodule g c hs) f.toLinearMap = f.toLinearMap := by
    let t := toConv (q.comp r.toAlgHom)
    apply LinearMap.ext
    intro x
    change atPoint t.ofConv (homComodule g c hs) f.toLinearMap x = _
    rw [homComodule_atPoint]
    let y' := atPoint (t⁻¹).ofConv g x
    have he : atPoint q d (f.toLinearMap y') = f.toLinearMap (atPoint q g' y') :=
      atPoint_natural q _ f.map_coact y'
    rw [pairCoordinate_corestrict_atPoint,pairCoordinate_corestrict_atPoint] at he
    have hx : atPoint t.ofConv g y' = x := by
      rw [show y' = atPoint (t⁻¹).ofConv g x from rfl,←atPoint_convMul,mul_inv_cancel,atPoint_convOne]
    rw [pairCoordinate_corestrict_atPoint] at hx
    exact he.trans (congrArg f.toLinearMap hx)
  apply scalar_on_fixed (homComodule g c hs) hs hc r hr hb hn hi (p := p.ofConv)
  intro a
  apply LinearMap.ext
  intro x
  rw [homComodule_atPoint,hp,LinearMap.smul_apply]
  have ha : atPoint p.ofConv g (atPoint (p⁻¹).ofConv g x) = x := by
    rw [←atPoint_convMul,mul_inv_cancel,atPoint_convOne]
  rw [pairCoordinate_corestrict_atPoint w e p.ofConv,hw₀,atPoint_convOne] at ha
  rw [ha]

#print axioms kernel_scalar_eq_one
end ClassicalFPP.ABPTV.InvariantDifferentials

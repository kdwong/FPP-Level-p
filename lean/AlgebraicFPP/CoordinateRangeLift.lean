import AlgebraicFPP.ComoduleDescent
import SharedGK.Subquotients.Multiplicities

/-! Lifting a descending vector through a compact epimorphism. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open TauCeti.Comodule
variable {A B U V : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- A vector coming from the quotient can be lifted through an
epimorphism with coefficients still defined on the quotient. -/
theorem lift_descending_vector {W : Type} [AddCommGroup W] [Module ℂ W]
    (φ : A →ₗc[ℂ] B) (hB : IsLinearlyReductive.{0} B)
    (a : TauCeti.Comodule ℂ A W) (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V)
    (q : U →ₗ[ℂ] V) (hq : (q.rTensor B).comp c.coact = d.coact.comp q)
    (hs : Function.Surjective q)
    (i : W →ₗ[ℂ] V)
    (hi : (i.rTensor B).comp (corestrictRationalComodule φ a).coact = d.coact.comp i)
    (w : W) :
    ∃ u : U, c.coact u ∈ LinearMap.range (φ.toLinearMap.lTensor U) ∧ q u = i w := by
  letI := a
  letI := c
  letI := d
  letI := corestrictRationalComodule φ a
  obtain ⟨T,hT,hw⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := A) w
  letI : FiniteDimensional ℂ T := hT
  letI := T.instComodule
  letI := corestrictRationalComodule φ T.instComodule
  let Q : Hom ℂ B U V := ⟨q,hq⟩
  let I : Hom ℂ B W V := ⟨i,hi⟩
  let J : Hom ℂ B T V := I.comp (corestrictHom φ T.subtype)
  obtain ⟨f,hf⟩ := postcompose_surjective (U := T) hB Q hs J
  let t : T := ⟨w,hw⟩
  exact ⟨f t,image_in_coordinate_range φ T.instComodule c f t,DFunLike.congr_fun hf t⟩

end ClassicalFPP.CompactFactor

import ClassicalFPP.SectionSixColumnSemisimple
import ClassicalFPP.RationalRegularTensor
import ClassicalFPP.PointRepresentation

/-! Rationality of the compact action on the tensor of exterior columns. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
variable {C V ι : Type} [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]
local notation "Pts" => WithConv (C →ₐ[ℂ] ℂ)

/-- The multiplication law on the group of points gives coassociativity
of the regular orbit coefficients of a basis. -/
theorem rational_of_basis (hC : AlgebraicPointsSeparate C)
    (ρ : Representation ℂ (Pts) V) (b : Basis ι ℂ V)
    (hr : ∀ i, HasRegularDifferential (MonoidHom.id (Pts)) 0 (fun k ↦ ρ k (b i)) 0) :
    ∃ c : TauCeti.Comodule ℂ C V, pointRepresentation c = ρ := by
  choose t ht using hr
  let f := b.constr ℂ t
  have he (p : Pts) (x : V) : LinearMap.tensorComponent p.ofConv.toLinearMap (f x) = ρ p x := by
    have hh : (LinearMap.tensorComponent p.ofConv.toLinearMap).comp f = ρ p := by
      apply b.ext
      intro i
      rw [LinearMap.comp_apply, show f (b i) = t i from b.constr_basis ℂ t i]
      exact (ht i).1 p
    exact LinearMap.congr_fun hh x
  have hco (x : V) : f.rTensor C (f x) = (cofree (B := C) (H := V)).coact (f x) := by
    apply tensor_eq_of_algebraicPoints hC
    intro q
    rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
    change f (LinearMap.tensorComponent (toConv q).ofConv.toLinearMap (f x)) =
      atPoint (toConv q).ofConv (cofree (B := C) (H := V)) (f x)
    rw [he]
    apply tensor_eq_of_algebraicPoints hC
    intro p
    change LinearMap.tensorComponent (toConv p).ofConv.toLinearMap _ =
      LinearMap.tensorComponent (toConv p).ofConv.toLinearMap _
    rw [he, tensorComponent_atPoint_cofree, he, map_mul, Module.End.mul_apply]
  let c : TauCeti.Comodule ℂ C V :=
    { coact := f
      coassoc := by
        apply LinearMap.ext
        intro x
        change TensorProduct.assoc ℂ V C C (f.rTensor C (f x)) = (Coalgebra.comul (R := ℂ)).lTensor V (f x)
        rw [hco, cofree_coact, LinearEquiv.apply_symm_apply]
      lTensor_counit_comp_coact := by
        apply LinearMap.ext
        intro x
        apply (TensorProduct.rid ℂ V).injective
        change LinearMap.tensorComponent (1 : Pts).ofConv.toLinearMap (f x) =
          TensorProduct.rid ℂ V (x ⊗ₜ[ℂ] (1 : ℂ))
        rw [he, map_one, Module.End.one_apply, TensorProduct.rid_tmul, one_smul] }
  exact ⟨c, MonoidHom.ext fun p ↦ LinearMap.ext (he p)⟩

namespace IntegralDatum
variable (R : IntegralDatum)
attribute [local instance] IntegralDatum.axisOrder

theorem rational_columns (hC : AlgebraicPointsSeparate C) (n : ℕ)
    (Y : TauCeti.Comodule ℂ C R.SmallSpace) :
    ∃ c : TauCeti.Comodule ℂ C (R.ColumnSpace n),
      pointRepresentation (B := C) (V := R.ColumnSpace n) c =
        R.columnRepresentation (K := Pts) (pointRepresentation (B := C) (V := R.SmallSpace) Y) n := by
  apply rational_of_basis (V := R.ColumnSpace n) hC _ (R.columnBasis n)
  intro i
  exact column_orbit_zero (K := Pts) (ρ := pointRepresentation (B := C) (V := R.SmallSpace) Y) n i
    (orbit_zero (C := C) (V := R.SmallSpace) (MonoidHom.id (Pts)) Y (fun _ ↦ rfl))

end IntegralDatum
end ClassicalFPP.SectionSix

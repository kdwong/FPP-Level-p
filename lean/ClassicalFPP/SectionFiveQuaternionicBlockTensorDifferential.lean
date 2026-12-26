import ClassicalFPP.SectionFiveQuaternionicTensorDifferential
import ClassicalFPP.SectionFiveQuaternionicDefiningPointBlocks

/-! The original rational tensor differential in the prescribed symplectic blocks. -/

noncomputable section
open LieAlgebra LieModule ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
variable (r : ℕ) (τ : CompactType (quaternionicCompactCoordinateAlgebra r))
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r
local notation "g" => LieAlgebra.Symplectic.sp (Fin r) ℂ
local notation "V" => (Fin τ.dim → ℂ)
local notation "E" => (Fin r ⊕ Fin r → ℂ)
local notation "F" => (Fin (r + r) → ℂ)
private local instance : TauCeti.Comodule ℂ B V := τ.action
private local instance : TauCeti.Comodule ℂ B E := quaternionicCompactBlockDefining r
private local instance : TauCeti.Comodule ℂ B F := quaternionicCompactDefiningRepresentation r
private local instance : TauCeti.Comodule ℂ B (V ⊗[ℂ] E) := TauCeti.Comodule.tensor ℂ B V E
private local instance : TauCeti.Comodule ℂ B (V ⊗[ℂ] F) := TauCeti.Comodule.tensor ℂ B V F
private local instance : LieRingModule g V := LieRingModule.compLieHom V
  ((lieAction V).comp (quaternionicCompactDefiningLieEquiv r).symm.toLieHom)
private local instance : LieModule ℂ g V := LieModule.compLieHom V
  ((lieAction V).comp (quaternionicCompactDefiningLieEquiv r).symm.toLieHom)
private local instance : LieRingModule g E := LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance : LieModule ℂ g E := LieModule.compLieHom E minusculeDefiningLieHom
private local instance : LieRingModule g F := LieRingModule.compLieHom F (originalDefiningSymplecticLieHom r)
private local instance : LieModule ℂ g F := LieModule.compLieHom F (originalDefiningSymplecticLieHom r)

/-- The rational tensor action, differentiated on the original compact group,
is the symplectic tensor action in its prescribed two-block coordinates. -/
theorem originalCompactBlockTensor_symplecticAction
    (D : AlgebraicGroupLieAlgebra ℂ B) (w : V ⊗[ℂ] E) :
    lieAction (V ⊗[ℂ] E) D w = ⁅quaternionicCompactDefiningLieEquiv r D, w⁆ := by
  let e := (originalDefiningBlockLieEquiv r).symm
  let f₀ : Hom ℂ B E F := transportHom (quaternionicCompactDefiningRepresentation r) e.toLinearEquiv
  let f := Hom.tensorMap (Hom.id ℂ B V) f₀
  let L := TensorProduct.LieModule.map (LieModuleHom.id : V →ₗ⁅ℂ,g⁆ V) e.toLieModuleHom
  have hf : Function.Injective f :=
    (TensorProduct.congr (LinearEquiv.refl ℂ V) e.toLinearEquiv).injective
  apply hf
  have hd := differential_natural D f w
  have ha := originalCompactTensor_symplecticAction r τ (quaternionicCompactDefiningLieEquiv r D) (f w)
  change lieAction (V ⊗[ℂ] F) ((quaternionicCompactDefiningLieEquiv r).symm
    (quaternionicCompactDefiningLieEquiv r D)) (f w) = _ at ha
  have ha' : lieAction (V ⊗[ℂ] F) D (f w) = ⁅quaternionicCompactDefiningLieEquiv r D, f w⁆ := by
    simpa only [LieEquiv.symm_apply_apply] using ha
  exact hd.symm.trans (ha'.trans (L.map_lie _ w).symm)

end ClassicalFPP.SectionFive

import ClassicalFPP.SectionFiveQuaternionicTensorDifferential
import ClassicalFPP.SectionFiveQuaternionicDefiningBlockEquiv
import ClassicalFPP.RationalConnectedIntertwiners

/-! Rational equivariance of the constructed symplectic tensor projections. -/

noncomputable section
open LieAlgebra LieModule TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ) (τ : CompactType (quaternionicCompactCoordinateAlgebra r))
local notation "B" => (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r)
local notation "g" => LieAlgebra.Symplectic.sp (Fin r) ℂ
local notation "V" => (Fin τ.dim → ℂ)
local notation "E" => (Fin r ⊕ Fin r → ℂ)
local notation "F" => (Fin (r + r) → ℂ)

private local instance rationalProjectionTypeComodule : TauCeti.Comodule ℂ B V := τ.action
private local instance rationalProjectionDefiningComodule : TauCeti.Comodule ℂ B F :=
  quaternionicCompactDefiningRepresentation r
private local instance rationalProjectionTensorComodule : TauCeti.Comodule ℂ B (V ⊗[ℂ] F) :=
  TauCeti.Comodule.tensor ℂ B V F
private local instance rationalProjectionTypeLieRing : LieRingModule g V :=
  LieRingModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv r).symm.toLieHom)
private local instance rationalProjectionTypeLieModule : LieModule ℂ g V :=
  LieModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv r).symm.toLieHom)
private local instance rationalProjectionFlatLieRing : LieRingModule g F :=
  LieRingModule.compLieHom F (originalDefiningSymplecticLieHom r)
private local instance rationalProjectionFlatLieModule : LieModule ℂ g F :=
  LieModule.compLieHom F (originalDefiningSymplecticLieHom r)
private local instance rationalProjectionBlockLieRing : LieRingModule g E :=
  LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance rationalProjectionBlockLieModule : LieModule ℂ g E :=
  LieModule.compLieHom E minusculeDefiningLieHom

/-- Every endomorphism intertwining the two-block symplectic tensor action
is the prescribed coordinate expression of a rational endomorphism of the
original compact tensor representation. -/
theorem originalCompactTensor_rationalEndomorphism_of_block
    (q : V ⊗[ℂ] E →ₗ[ℂ] V ⊗[ℂ] E)
    (hq : ∀ X : g, ∀ w : V ⊗[ℂ] E, q ⁅X, w⁆ = ⁅X, q w⁆) :
    ∃ f : Hom ℂ B (V ⊗[ℂ] F) (V ⊗[ℂ] F),
      ∀ w, TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V)
          (originalDefiningBlockLieEquiv r).toLinearMap (f w) =
        q (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V)
          (originalDefiningBlockLieEquiv r).toLinearMap w) := by
  let e₀ := originalDefiningBlockLieEquiv r
  let e : V ⊗[ℂ] F ≃ₗ⁅ℂ,g⁆ V ⊗[ℂ] E :=
    { TensorProduct.congr (LinearEquiv.refl ℂ V) e₀.toLinearEquiv with
      map_lie' := fun {X w} ↦ (TensorProduct.LieModule.map
        (LieModuleHom.id : V →ₗ⁅ℂ,g⁆ V) e₀.toLieModuleHom).map_lie X w }
  let Q : V ⊗[ℂ] E →ₗ⁅ℂ,g⁆ V ⊗[ℂ] E := ⟨q, fun {X w} ↦ hq X w⟩
  let f := e.symm.toLieModuleHom.comp (Q.comp e.toLieModuleHom)
  have he (D : AlgebraicGroupLieAlgebra ℂ B) (w : V ⊗[ℂ] F) :
      lieAction (V ⊗[ℂ] F) D w = ⁅quaternionicCompactDefiningLieEquiv r D, w⁆ := by
    have hz := originalCompactTensor_symplecticAction r τ
      (quaternionicCompactDefiningLieEquiv r D) w
    change lieAction _ ((quaternionicCompactDefiningLieEquiv r).symm
      (quaternionicCompactDefiningLieEquiv r D)) w = _ at hz
    simpa only [LieEquiv.symm_apply_apply] using hz
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Module.Finite.equiv (quaternionicCompactDefiningLieEquiv r).toLinearEquiv.symm
  have hcol := colinear_of_lieIntertwining_of_connected
    (quaternionicCompactAlgebraicPointsSeparate r) (quaternionicCompactCoordinate_connected r)
    f.toLinearMap (fun D w ↦ (congrArg f (he D w)).trans
      ((f.map_lie _ w).trans (he D (f w)).symm))
  refine ⟨⟨f.toLinearMap, hcol⟩, fun w ↦ ?_⟩
  have heq : e.toLinearMap = TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V)
      (originalDefiningBlockLieEquiv r).toLinearMap := by
    apply TensorProduct.ext'
    intro u z
    rfl
  change (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V)
      (originalDefiningBlockLieEquiv r).toLinearMap) (f w) =
    q ((TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V)
      (originalDefiningBlockLieEquiv r).toLinearMap) w)
  rw [← heq]
  change e (e.symm (q (e w))) = q (e w)
  exact e.apply_symm_apply _

end ClassicalFPP.SectionFive

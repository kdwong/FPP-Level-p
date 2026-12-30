import ClassicalFPP.SectionFourSignPlaneExtremalAntipode
import ClassicalFPP.SectionFourSignPlaneExtremalCoaction
import ClassicalFPP.RationalFiniteDual
import ClassicalFPP.InjectiveCorestriction

/-! Inducing coefficients obtained from the dual extremal flags. -/

noncomputable section

open Module Matrix TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

open SectionFour.RealPlane

variable {A B g I Y : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module ℂ Y]
  {P : GKCoordinates B g} [P.Presentation] {X : Representations P}
  {π : I → g →ₗ⁅ℂ⁆ planeLie}
  {γ : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {χ : GroupLike ℂ B}

private def opposite : (I → Bool) ≃ (I → Bool) where
  toFun u i := !u i
  invFun u i := !u i
  left_inv u := funext fun i ↦ Bool.not_not (u i)
  right_inv u := funext fun i ↦ Bool.not_not (u i)

omit [DecidableEq I] [Fintype I] in
private theorem opposite_involutive (u : I → Bool) :
    opposite (opposite u) = u :=
  opposite.symm_apply_apply u

local notation "C" => fun t u : I → Bool ↦ (χ : B) * ∏ i, γ i
  (planeOrthogonalGenericMatrix.det * planeOrthogonalPowerCoefficient 2 (t i) (u i))

/-- The coefficient map into the inducing tensor pairs each extremal
vector with the flag of opposite circle weights in the dual compact type. -/
def extremalDualCoefficient
    (Z : DiscretePlaneTensorRealization X (fun _ ↦ 2) π γ χ)
    (z : (I → Bool) → Y) : Module.Dual ℂ Y →ₗ[ℂ] X.V :=
  ∑ u, (Module.Dual.eval ℂ Y (z (opposite u))).smulRight (Z.orientedExtremalVector u)

theorem extremalDualCoefficient_apply
    (Z : DiscretePlaneTensorRealization X (fun _ ↦ 2) π γ χ)
    (z : (I → Bool) → Y) (ℓ : Module.Dual ℂ Y) :
    Z.extremalDualCoefficient z ℓ =
      ∑ u, ℓ (z (fun i ↦ !u i)) • Z.orientedExtremalVector u := by
  simp only [extremalDualCoefficient, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rfl

/-- The coefficient at the positive extremal multi-index is evaluation
on the flag of all negative orientations. -/
theorem extremalDualCoefficient_positive_coord
    (Z : DiscretePlaneTensorRealization X (fun _ ↦ 2) π γ χ)
    (z : (I → Bool) → Y) (ℓ : Module.Dual ℂ Y) :
    Z.basis.coord (fun _ ↦ (true, 0)) (Z.extremalDualCoefficient z ℓ) = ℓ (z (fun _ ↦ false)) := by
  classical
  let u₀ : I → Bool := fun _ ↦ true
  rw [Z.extremalDualCoefficient_apply, map_sum, Finset.sum_eq_single u₀]
  · change Z.basis.coord (fun _ ↦ (true, 0))
      (ℓ (z (fun _ ↦ false)) • ((∏ _i : I, (1 : ℂ)) • Z.basis (fun _ ↦ (true, 0)))) = _
    rw [Finset.prod_const_one, one_smul, map_smul, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro u _ hu
    have hne : (fun i ↦ (u i, (0 : ℕ))) ≠ (fun _ ↦ (true, 0)) := fun he ↦
      hu (funext fun i ↦ congrArg (fun f : I → Bool × ℕ ↦ (f i).1) he)
    change Z.basis.coord (fun _ ↦ (true, 0))
      (ℓ (z (fun i ↦ !u i)) • ((∏ i, if u i then (1 : ℂ) else -1) •
        Z.basis (fun i ↦ (u i, 0)))) = 0
    simp only [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
      hne, if_false, smul_zero]
  · simp

/-- The opposite-weight coefficient map intertwines restriction of the
finite-dimensional contragredient with the full compact inducing action. -/
theorem extremalDualCoefficient_colinear [FiniteDimensional ℂ Y]
    (Z : DiscretePlaneTensorRealization X (fun _ ↦ 2) π γ χ)
    (r : A →ₐc[ℂ] B) (d : TauCeti.Comodule ℂ A Y) (hA : AlgebraicPointsSeparate A)
    (z : (I → Bool) → Y) (hχ : (χ : B) * (χ : B) = 1)
    (hz : ∀ u, (corestrictRationalComodule r.toCoalgHom d).coact (z u) =
      ∑ t, z t ⊗ₜ[ℂ] (C) t u) :
    (Z.extremalDualCoefficient z).rTensor B ∘ₗ
      (corestrictRationalComodule r.toCoalgHom (finiteDual d hA)).coact =
        X.coact ∘ₗ Z.extremalDualCoefficient z := by
  classical
  let R := r.toCoalgHom.toLinearMap
  let L := Z.extremalDualCoefficient z
  let w := Z.orientedExtremalVector
  have hL (ℓ : Module.Dual ℂ Y) : L ℓ = ∑ u, ℓ (z (opposite u)) • w u :=
    Z.extremalDualCoefficient_apply z ℓ
  apply LinearMap.ext
  intro ℓ
  apply CompactHecke.tensor_eq_of_components
  intro p
  change LinearMap.tensorComponent p
    (TensorProduct.map L LinearMap.id
      (TensorProduct.map LinearMap.id R ((finiteDual d hA).coact ℓ))) =
      LinearMap.tensorComponent p (X.coact (L ℓ))
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id,
    LinearMap.tensorComponent_map, LinearMap.id_apply]
  have hS (a b : I → Bool) : HopfAlgebra.antipode ℂ ((C) a b) =
      (C) (opposite b) (opposite a) :=
    planeOrthogonalExtremalTensorCoefficient_antipode γ χ hχ a b
  have hcoef (u : I → Bool) :
      LinearMap.tensorComponent (p.comp R) ((finiteDual d hA).coact ℓ) (z (opposite u)) =
        ∑ t, p ((C) u t) * ℓ (z (opposite t)) := by
    rw [finiteDual_component]
    have hR : (p.comp R).comp (HopfAlgebra.antipode ℂ) =
        (p.comp (HopfAlgebra.antipode ℂ)).comp R := by
      apply LinearMap.ext
      intro a
      exact congrArg p (BialgHomClass.map_antipode r a)
    have hc := congrArg (LinearMap.tensorComponent (p.comp (HopfAlgebra.antipode ℂ))) (hz (opposite u))
    change LinearMap.tensorComponent (p.comp (HopfAlgebra.antipode ℂ))
      (TensorProduct.map LinearMap.id R (d.coact (z (opposite u)))) = _ at hc
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply] at hc
    rw [hR, hc, map_sum, map_sum]
    simp only [LinearMap.tensorComponent_tmul, LinearMap.comp_apply, map_smul, hS,
      opposite_involutive, smul_eq_mul]
    apply Fintype.sum_equiv opposite
    intro t
    rw [opposite_involutive]
  rw [hL, hL]
  simp only [hcoef, map_sum, map_smul, Z.orientedExtremalVector_coact, LinearMap.tensorComponent_tmul,
    Finset.sum_smul, Finset.smul_sum, smul_smul, w]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_comm]

end ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

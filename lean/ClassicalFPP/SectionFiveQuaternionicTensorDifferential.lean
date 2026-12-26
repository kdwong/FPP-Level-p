import ClassicalFPP.SectionFiveQuaternionicLieSpan
import ClassicalFPP.RationalTangent

/-! The original rational tensor differential is the symplectic tensor action. -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
open LieAlgebra LieModule TauCeti.Comodule
open scoped TensorProduct
attribute [local instance] LieRing.ofAssociativeRing

namespace ClassicalFPP.SectionFive

/-- Differentiating the original rational tensor product gives the tensor
action of the standard symplectic Lie algebra. -/
theorem originalCompactTensor_symplecticAction (r : ℕ)
    (τ : CompactType (quaternionicCompactCoordinateAlgebra r)) :
    letI := τ.action
    letI := quaternionicCompactDefiningRepresentation r
    letI := TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r)
      (Fin τ.dim → ℂ) (Fin (r + r) → ℂ)
    let dM := (lieAction (Fin τ.dim → ℂ)).comp
      (quaternionicCompactDefiningLieEquiv r).symm.toLieHom
    let dE := originalDefiningSymplecticLieHom r
    let dT := (lieAction ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin (r + r) → ℂ))).comp
      (quaternionicCompactDefiningLieEquiv r).symm.toLieHom
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ dM
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin τ.dim → ℂ) := LieModule.compLieHom _ dM
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin (r + r) → ℂ) := LieRingModule.compLieHom _ dE
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin (r + r) → ℂ) := LieModule.compLieHom _ dE
    ∀ (X : LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (z : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin (r + r) → ℂ)),
      dT X z = ⁅X, z⁆ := by
  intro dM dE dT
  letI := τ.action
  letI := quaternionicCompactDefiningRepresentation r
  letI := TauCeti.Comodule.tensor ℂ
    (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r)
    (Fin τ.dim → ℂ) (Fin (r + r) → ℂ)
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ dM
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin τ.dim → ℂ) := LieModule.compLieHom _ dM
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin (r + r) → ℂ) := LieRingModule.compLieHom _ dE
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (Fin (r + r) → ℂ) := LieModule.compLieHom _ dE
  intro X z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, lie_add, ha, hb]
  | tmul a b =>
    change coactComponent
      (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r)
        ((quaternionicCompactDefiningLieEquiv r).symm X))
      (a ⊗ₜ[ℂ] b) = _
    rw [differential_tensor]
    change dM X a ⊗ₜ[ℂ] b + a ⊗ₜ[ℂ] dE X b = _
    exact (TensorProduct.LieModule.lie_tmul_right X a b).symm

end ClassicalFPP.SectionFive

import ClassicalFPP.SectionFiveQuaternionicIndependentSymmetricHom
import ClassicalFPP.SectionFiveQuaternionicLineRestrictionTangent

/-! The normalized independent-factor intertwiner is rational on every original quaternionic line. -/

noncomputable section
open LieAlgebra LieModule TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped DirectSum TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicCompactLineRestriction quaternionicCompactLineCoordinate
  quaternionicCompactLineSymmetric quaternionicSymmetricTensorFactorComodule

/-- The original compact highest-weight hypothesis gives a single
nonzero normalized map that is rationally equivariant for every prescribed
independent quaternionic line. -/
theorem originalCompactType_independentLines_rational_hom
    (n : ℕ) (η : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (lam : Fin (n + 1) → ℕ)
    (hη : OriginalCompactTypeHighest n η (minusculeRowWeight (fun i ↦ (lam i : ℂ)))) :
    let W := ⨂[ℂ] i : Fin (n + 1), Sym[ℂ]^(lam i) (ℂ × ℂ)
    letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
    ∃ (u : Fin η.dim → ℂ) (f : (Fin η.dim → ℂ) →ₗ[ℂ] W),
      u ≠ 0 ∧ f ≠ 0 ∧ f u = quaternionicResidualCoefficientHighest lam ∧
        ∀ i : Fin (n + 1),
          (f.rTensor (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1)).comp
            (corestrictRationalComodule (quaternionicCompactLineRestriction (n + 1) i).toCoalgHom η.action).coact =
              (quaternionicSymmetricTensorFactorComodule lam i).coact.comp f := by
  let W := ⨂[ℂ] i : Fin (n + 1), Sym[ℂ]^(lam i) (ℂ × ℂ)
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  let B := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (n + 1)
  let C := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1
  let G := ⨁ _ : Fin (n + 1), LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  let d := quaternionicIndependentCompactLieAction (n + 1) η
  let e := quaternionicSymmetricTensorLieAction lam
  letI : LieRingModule G (Fin η.dim → ℂ) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ G (Fin η.dim → ℂ) := LieModule.compLieHom _ d
  letI : LieRingModule G W := LieRingModule.compLieHom _ e
  letI : LieModule ℂ G W := LieModule.compLieHom _ e
  obtain ⟨u, hu, f, hf, hfu⟩ := originalCompactType_independentLines_symmetric_hom n η lam hη
  refine ⟨u, f.toLinearMap, hu, ?_, hfu, fun i ↦ ?_⟩
  · intro hz
    apply hf
    exact LieModuleHom.ext (fun v ↦ LinearMap.congr_fun hz v)
  · letI := corestrictRationalComodule (quaternionicCompactLineRestriction (n + 1) i).toCoalgHom η.action
    letI := quaternionicSymmetricTensorFactorComodule lam i
    letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ C) :=
      Module.Finite.equiv (quaternionicCompactDefiningLieEquiv 1).toLinearEquiv.symm
    apply colinear_of_lieIntertwining_of_connected
      (quaternionicCompactAlgebraicPointsSeparate 1) (quaternionicCompactCoordinate_connected 1)
    intro D v
    obtain ⟨X, rfl⟩ := quaternionicCompactLineTangentHom_surjective D
    have hD : coordinateTangentMap (quaternionicCompactLineRestriction (n + 1) i)
        (quaternionicCompactLineTangentHom X) =
          (quaternionicCompactDefiningLieEquiv (n + 1)).symm (minusculeLineLieHom i X) := by
      have ht := congrArg (quaternionicCompactDefiningLieEquiv (n + 1)).symm
        (quaternionicCompactLineRestriction_tangent (n + 1) i X)
      simpa only [LieEquiv.symm_apply_apply] using ht
    have hs : lieAction (Fin η.dim → ℂ) (quaternionicCompactLineTangentHom X) v =
        quaternionicIndependentCompactLieAction (n + 1) η
          (DirectSum.of (fun _ : Fin (n + 1) ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) i X) v := by
      letI := η.action
      change LinearMap.tensorComponent (tangentFunctional C (quaternionicCompactLineTangentHom X))
        (TensorProduct.map LinearMap.id (quaternionicCompactLineRestriction (n + 1) i).toCoalgHom.toLinearMap
          (η.action.coact v)) = _
      rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
      change LinearMap.tensorComponent
        ((tangentFunctional C (quaternionicCompactLineTangentHom X)).comp
          (quaternionicCompactLineRestriction (n + 1) i).toCoalgHom.toLinearMap) (η.action.coact v) = _
      rw [← coordinateTangentMap_functional, hD]
      change lieAction (Fin η.dim → ℂ)
          ((quaternionicCompactDefiningLieEquiv (n + 1)).symm (minusculeLineLieHom i X)) v =
        lieAction (Fin η.dim → ℂ)
          ((quaternionicCompactDefiningLieEquiv (n + 1)).symm
            (minusculeIndependentLinesLieHom
              (DirectSum.of (fun _ : Fin (n + 1) ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) i X))) v
      rw [minusculeIndependentLinesLieHom_of]
    change f (lieAction (Fin η.dim → ℂ) (quaternionicCompactLineTangentHom X) v) =
      quaternionicSymmetricTensorFactorLieAction lam i X (f v)
    rw [hs]
    have h := f.map_lie (DirectSum.of
      (fun _ : Fin (n + 1) ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) i X) v
    change f (quaternionicIndependentCompactLieAction (n + 1) η
      (DirectSum.of (fun _ : Fin (n + 1) ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) i X) v) =
        quaternionicSymmetricTensorLieAction lam
          (DirectSum.of (fun _ : Fin (n + 1) ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) i X) (f v) at h
    rwa [quaternionicSymmetricTensorLieAction_of] at h

end ClassicalFPP.SectionFive

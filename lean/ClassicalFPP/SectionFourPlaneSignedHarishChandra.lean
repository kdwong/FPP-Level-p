import SharedGK.RationalRepresentations.RealPoints
import ClassicalFPP.SectionFourPlaneSignedProperties
import ClassicalFPP.SectionFourPlaneOriginalCompactInduction

/-!
# Compact compatibility under the plane determinant twist

The determinant sign is smooth and locally equal to one near the identity.
Its scalar twist preserves smooth local finiteness, admissibility, compact
covariance, the compact differential, and finite generation under the
unchanged Lie action.
-/

noncomputable section
open Filter Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance signedHarishChandraReal (D : Type*) [AddCommGroup D] [Module ℂ D] :
    Module ℝ D := Module.restrictScalars ℝ ℂ D

private local instance signedHarishChandraTower (D : Type*) [AddCommGroup D] [Module ℂ D] :
    IsScalarTower ℝ ℂ D := IsScalarTower.restrictScalars ℝ ℂ D

local notation "O₂" => planeOriginalPlaneCompact
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

variable {D : Type*} [AddCommGroup D] [Module ℂ D]

/-- The determinant twist of the actual orthogonal-plane representation
preserves compact compatibility for the same Lie action. -/
theorem planeSignedFibre_compactCompatibility
    (ρ : Representation ℂ O₂ D)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
    (m : ℕ)
    (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      (O₂).subtype ρ
      (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) :
    SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      (O₂).subtype (planeSignedFibreRepresentation ρ m)
      (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom) := by
  let χ := planePlaneDetSign ^ m
  let σ' := σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom
  rcases h with ⟨hi, hsmooth, hcov, hdiff⟩
  refine ⟨hi, planeSignedFibre_smoothLocallyFinite ρ m hsmooth, ?_, ?_⟩
  · intro k X v
    change (χ k : ℂ) • ρ k (σ' X v) =
      σ' (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
        (mfderiv I₂ I₂ (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ ↦
          (O₂).subtype k * g * ((O₂).subtype k)⁻¹) 1).toLinearMap X)
        ((χ k : ℂ) • ρ k v)
    rw [map_smul, hcov k X v]
  · intro S hS hs v X
    let T : Subrepresentation ρ :=
      ⟨S.toSubmodule, fun k w hw => by
        have hw' := S.apply_mem_toSubmodule k hw
        have hs' := S.toSubmodule.smul_mem (↑((χ k)⁻¹) : ℂ) hw'
        change (↑((χ k)⁻¹) : ℂ) • ((χ k : ℂ) • ρ k w) ∈ S.toSubmodule at hs'
        simpa only [smul_smul, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, one_smul] using hs'⟩
    have hrep : S.toRepresentation = scalarCharacterTwist χ T.toRepresentation := by
      ext k w
      rfl
    have htw : IsSmoothFiniteRepresentation (I := Iₒ) hS
        (scalarCharacterTwist χ S.toRepresentation) :=
      isSmoothFiniteRepresentation_scalarCharacterTwist χ
        (planePlaneDetSign_pow_smooth_value m) hS S.toRepresentation hs
    have htwice : scalarCharacterTwist χ
        (scalarCharacterTwist χ T.toRepresentation) = T.toRepresentation := by
      have hinv : χ⁻¹ = χ := planePlaneDetSign_pow_inv m
      simpa only [hinv] using
        scalarCharacterTwist_inv χ T.toRepresentation
    rw [hrep, htwice] at htw
    have hχevent := planePlaneDetSign_pow_eventually_one m
    have hevent : (fun k : O₂ => S.toRepresentation k v) =ᶠ[𝓝 (1 : O₂)]
        (fun k : O₂ => T.toRepresentation k v) := by
      filter_upwards [hχevent] with k hk
      apply Subtype.ext
      change (χ k : ℂ) • ρ k (v : D) = ρ k (v : D)
      rw [hk]
      simp
    have hderiv : finiteOrbitDerivative (I := Iₒ) hS S.toRepresentation v X =
        finiteOrbitDerivative (I := Iₒ) hS T.toRepresentation v X := by
      let e := (Module.finBasis ℂ S.toSubmodule).equivFun
      apply e.injective
      rw [finiteOrbitDerivative_map hS S.toRepresentation e hs,
        finiteOrbitDerivative_map hS T.toRepresentation e htw]
      have hevent' : (fun k : O₂ => e (S.toRepresentation k v)) =ᶠ[𝓝 (1 : O₂)]
          (fun k : O₂ => e (T.toRepresentation k v)) :=
        hevent.mono (fun _ hk => congrArg e hk)
      exact congrArg (fun F : GroupLieAlgebra Iₒ O₂ →L[ℝ] (Fin (Module.finrank ℂ S.toSubmodule) → ℂ) => F X)
        hevent'.mfderiv_eq
    have hold := hdiff T hS htw v X
    rw [← hderiv] at hold
    exact hold

/-- The determinant-sign twist of the restriction extends uniquely to
an algebraic Harish–Chandra module with unchanged Lie action. -/
theorem planeSignedFibre_harishChandra
    (A : ComplexifiedPair (IG := I₂) (IC := Iₒ) (O₂).subtype)
    (π : Representation ℂ A.K D)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D) (m : ℕ)
    (h : IsHarishChandraModule A.pair π
      (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) :
    ∃! τ : Representation ℂ A.K D,
      IsHarishChandraModule A.pair τ
        (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom) ∧
      τ.comp A.r = planeSignedFibreRepresentation (π.comp A.r) m := by
  obtain ⟨hc, ha, hf⟩ := (A.isHarishChandraModule_iff_smoothCompatibility h.1.1).mp h
  exact A.harishChandra_iff_unique_action.mp
    ⟨planeSignedFibre_compactCompatibility _ σ m hc, planeSignedFibre_admissible _ m ha, hf⟩

end ClassicalFPP.SectionFour.RealPlane

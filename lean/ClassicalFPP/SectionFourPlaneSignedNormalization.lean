import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourPlaneRealSignCharacter
import ClassicalFPP.SectionFourPlaneOriginalNormalization
import ClassicalFPP.SectionFourPlaneOriginalInducing

/-!
# The signed normalized character on the original real plane parabolic

The real-line determinant sign restricts on the compact intersection to
the orthogonal plane determinant sign. It is locally constant at the
identity. Consequently, adjoining any integral power of this sign to the
original normalized character leaves its Lie differential and the
corresponding inducing Lie action unchanged.
-/

noncomputable section
open Filter Matrix Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Iₚ" => 𝓘(ℝ, planeRealParabolicAlgebra)
local notation "P" => planeRealParabolicGroup

/-- The normalized line--plane character with an integral sign parity. -/
def planeSignedNormalizedCharacter (m : ℕ) (x t : ℂ) : P →* ℂˣ :=
  planeNormalizedCharacter x t * planeLineDetSign ^ m

theorem planeSignedNormalizedCharacter_smooth (m : ℕ) (x t : ℂ) :
    ContMDiff Iₚ 𝓘(ℝ, ℂ) ∞ (planeSignedNormalizedCharacter m x t) :=
  (planeNormalizedCharacter_smooth x t).mul (planeLineDetSign_smooth.pow m)

theorem planeSignedNormalizedCharacter_eventuallyEq (m : ℕ) (x t : ℂ) :
    planeSignedNormalizedCharacter m x t =ᶠ[𝓝 (1 : P)]
      planeNormalizedCharacter x t := by
  filter_upwards [planeLineDetSign_eventually_one] with p hp
  simp [planeSignedNormalizedCharacter, hp]

/-- The sign parity contributes zero to the differential of the normalized character. -/
theorem planeSignedNormalizedCharacter_differential (m : ℕ) (x t : ℂ)
    (X : GroupLieAlgebra Iₚ P) :
    scalarCharacterLieDifferential (planeSignedNormalizedCharacter m x t)
      (planeSignedNormalizedCharacter_smooth m x t) X =
    scalarCharacterLieDifferential (planeNormalizedCharacter x t)
      (planeNormalizedCharacter_smooth x t) X := by
  change LieGroups.unitsLieAlgebraEquiv (A := ℂ)
    (LieGroups.homLieDifferential (I := Iₚ) (J := 𝓘(ℝ, ℂ))
      (planeSignedNormalizedCharacter m x t) X) =
    LieGroups.unitsLieAlgebraEquiv (A := ℂ)
    (LieGroups.homLieDifferential (I := Iₚ) (J := 𝓘(ℝ, ℂ))
      (planeNormalizedCharacter x t) X)
  congr 1
  change (mfderiv Iₚ 𝓘(ℝ, ℂ) (planeSignedNormalizedCharacter m x t) 1) X =
    (mfderiv Iₚ 𝓘(ℝ, ℂ) (planeNormalizedCharacter x t) 1) X
  rw [(planeSignedNormalizedCharacter_eventuallyEq m x t).mfderiv_eq]
  rfl

/-- The actual Levi inflation with the signed normalized character. -/
def planeSignedOriginalInducingAction {D : Type*} [AddCommGroup D] [Module ℂ D]
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
    (m : ℕ) (x t : ℂ) :
    (ℂ ⊗[ℝ] GroupLieAlgebra Iₚ P) →ₗ⁅ℂ⁆ Module.End ℂ D :=
  normalizedParabolicInducingLieAction planeOriginalLeviProjection planeOriginalLeviProjection_smooth
    (planeSignedNormalizedCharacter m x t)
    (planeSignedNormalizedCharacter_smooth m x t)
    (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)

/-- Sign parity does not alter the original inducing Lie action. -/
theorem planeSignedOriginalInducingAction_eq {D : Type*} [AddCommGroup D] [Module ℂ D]
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
    (m : ℕ) (x t : ℂ) :
    planeSignedOriginalInducingAction σ m x t = planeOriginalInducingAction σ x t := by
  apply LieHom.ext
  intro Z
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add Z W hZ hW => simpa only [map_add, hZ, hW]
  | tmul z X =>
    have h (d : D) :
        planeSignedOriginalInducingAction σ m x t (1 ⊗ₜ[ℝ] X) d =
          planeOriginalInducingAction σ x t (1 ⊗ₜ[ℝ] X) d := by
      rw [planeSignedOriginalInducingAction, planeOriginalInducingAction,
        normalizedParabolicInducingLieAction_real_apply,
        normalizedParabolicInducingLieAction_real_apply,
        planeSignedNormalizedCharacter_differential]
    have he := LinearMap.ext h
    have hz := congrArg (fun T : Module.End ℂ D ↦ z • T) he
    change planeSignedOriginalInducingAction σ m x t (z ⊗ₜ[ℝ] X) =
      planeOriginalInducingAction σ x t (z ⊗ₜ[ℝ] X)
    simpa only [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hz

/-- On the compact intersection, the signed normalized character is the
`m`-th power of the determinant sign of the orthogonal plane factor. -/
theorem planeSignedNormalizedCharacter_compact_apply (m : ℕ) (x t : ℂ)
    (c : planeOriginalCompactIntersection) :
    (planeSignedNormalizedCharacter m x t
      (⟨c.val, c.property.1⟩ : P) : ℂ) =
      (SignType.sign (planeOriginalCompactPlaneProjection c).val.val.det : ℂ) ^ m := by
  have hχ : planeNormalizedCharacter x t (⟨c.val, c.property.1⟩ : P) = 1 := by
    exact DFunLike.congr_fun
      (normalizedCharacter_comp_compact_eq_one planeBlockIndices
        (planeExponentFunctional x t))
      (planeOriginalIntersectionInclusion c)
  change (planeNormalizedCharacter x t (⟨c.val, c.property.1⟩ : P) : ℂ) *
    (planeLineDetSign (⟨c.val, c.property.1⟩ : P) : ℂ) ^ m = _
  rw [hχ, Units.val_one, one_mul, planeLineDetSign_compact]

end ClassicalFPP.SectionFour.RealPlane

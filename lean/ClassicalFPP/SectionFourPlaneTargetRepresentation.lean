import ClassicalFPP.SectionFourPlaneCompactLie
import ClassicalFPP.SectionFourPlaneWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteTensorProductDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction

/-! The target Lie submodule is a subrepresentation of the original
special orthogonal group, with its original differentiated action. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct SpecialOrthogonalCayley Matrix.Norms.Operator

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance targetReal (U : Type*) [AddCommGroup U] [Module ℂ U] : Module ℝ U :=
  Module.restrictScalars ℝ ℂ U

private local instance targetTower (U : Type*) [AddCommGroup U] [Module ℂ U] :
    IsScalarTower ℝ ℂ U := IsScalarTower.restrictScalars ℝ ℂ U

local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [LieRingModule compactLie W] [LieModule ℂ compactLie W]

theorem planeSourceRepresentation_real_differential
    (X : GroupLieAlgebra Iₖ planeCompactGroup) (Y : symmetricTracefree) :
    finiteRepresentationDifferential inferInstance planeSourceRepresentation
      planeSourceRepresentation_smooth X Y = ⁅planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X), Y⁆ := by
  apply Subtype.ext
  rw [planeSourceRepresentation_differential, source_lie_val, planeCompactLieEquiv_tmul,
    one_smul]

theorem planeTensorRepresentation_real_differential
    (τ : Representation ℂ planeCompactGroup W)
    (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
    (hτd : ∀ (X : GroupLieAlgebra Iₖ planeCompactGroup) (w : W),
      finiteRepresentationDifferential inferInstance τ hτ X w =
        ⁅planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X), w⁆)
    (hστ : IsSmoothFiniteRepresentation (I := Iₖ)
      (W := symmetricTracefree ⊗[ℂ] W) inferInstance
      (planeSourceRepresentation.tprod τ))
    (X : GroupLieAlgebra Iₖ planeCompactGroup) (z : symmetricTracefree ⊗[ℂ] W) :
    finiteRepresentationDifferential (V := symmetricTracefree ⊗[ℂ] W)
      inferInstance (planeSourceRepresentation.tprod τ) hστ X z =
      ⁅planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X), z⁆ := by
  induction z using TensorProduct.induction_on with
  | zero =>
    exact (map_zero (finiteRepresentationDifferential inferInstance
      (planeSourceRepresentation.tprod τ) hστ X)).trans
        (map_zero (LieModule.toEnd ℂ compactLie (symmetricTracefree ⊗[ℂ] W)
          (planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X)))).symm
  | add z w hz hw =>
    rw [map_add, hz, hw]
    exact (map_add (LieModule.toEnd ℂ compactLie (symmetricTracefree ⊗[ℂ] W)
      (planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X))) z w).symm
  | tmul Y w =>
    rw [finiteRepresentationDifferential_tprod_tmul planeSourceRepresentation τ
      inferInstance inferInstance inferInstance planeSourceRepresentation_smooth hτ hστ,
      planeSourceRepresentation_real_differential, hτd,
      TensorProduct.LieModule.lie_tmul_right]

/-- Compact invariance follows from the original orbit differential;
it is not a separate hypothesis about the target component. -/
theorem planeTargetSubmodule_invariant
    (τ : Representation ℂ planeCompactGroup W)
    (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
    (hτd : ∀ (X : GroupLieAlgebra Iₖ planeCompactGroup) (w : W),
      finiteRepresentationDifferential inferInstance τ hτ X w =
        ⁅planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X), w⁆)
    (k : ℕ) (v : W) (g : planeCompactGroup) (z : symmetricTracefree ⊗[ℂ] W)
    (hz : z ∈ targetSubmodule (k : ℂ) v) :
    (planeSourceRepresentation.tprod τ) g z ∈ targetSubmodule (k : ℂ) v := by
  obtain ⟨hT, hστ⟩ := isSmoothFiniteRepresentation_tprod planeSourceRepresentation τ
    inferInstance inferInstance planeSourceRepresentation_smooth hτ
  have hinv := submodule_invariant_of_finiteRepresentationDifferential
    (V := symmetricTracefree ⊗[ℂ] W)
    hT (planeSourceRepresentation.tprod τ) hστ (targetSubmodule (k : ℂ) v).toSubmodule
    (fun X z hz ↦ ?_)
  · exact hinv g z hz
  · rw [planeTensorRepresentation_real_differential τ hτ hτd hστ]
    exact (targetSubmodule (k : ℂ) v).lie_mem hz

/-- The original special orthogonal representation on the target
generated inside the tensor product. -/
def planeTargetRepresentation
    (τ : Representation ℂ planeCompactGroup W)
    (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
    (hτd : ∀ (X : GroupLieAlgebra Iₖ planeCompactGroup) (w : W),
      finiteRepresentationDifferential inferInstance τ hτ X w =
        ⁅planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X), w⁆)
    (k : ℕ) (v : W) : Representation ℂ planeCompactGroup (targetSubmodule (k : ℂ) v) where
  toFun g :=
    { toFun z := ⟨(planeSourceRepresentation.tprod τ) g z.val,
        planeTargetSubmodule_invariant τ hτ hτd k v g z.val z.property⟩
      map_add' z w := by apply Subtype.ext; exact map_add _ _ _
      map_smul' c z := by apply Subtype.ext; exact map_smul _ _ _ }
  map_one' := by ext z; simp
  map_mul' g h := by ext z; simp [map_mul, Module.End.mul_apply]

@[simp] theorem planeTargetRepresentation_val
    (τ : Representation ℂ planeCompactGroup W)
    (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
    (hτd : ∀ (X : GroupLieAlgebra Iₖ planeCompactGroup) (w : W),
      finiteRepresentationDifferential inferInstance τ hτ X w =
        ⁅planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X), w⁆)
    (k : ℕ) (v : W) (g : planeCompactGroup) (z : targetSubmodule (k : ℂ) v) :
    (planeTargetRepresentation τ hτ hτd k v g z).val =
      (planeSourceRepresentation.tprod τ) g z.val := rfl

end ClassicalFPP.SectionFour.RealPlane

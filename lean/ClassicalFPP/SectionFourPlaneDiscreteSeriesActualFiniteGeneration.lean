import SharedGK.RationalRepresentations.RealPoints
import SharedGK.Modules.LiePullback
import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactDifferential
import ClassicalFPP.SectionFourPlaneDiscreteSeriesFiniteGeneration
import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactAdmissibility

/-! Finite generation for the actual complexified plane Lie action. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix Manifold ContDiff TensorProduct Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝔤₂" =>
  GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
    (Matrix.GeneralLinearGroup (Fin 2) ℝ)

/-- The two lowest weight vectors generate the entire two-string space under
the actual complexified plane Lie algebra. -/
theorem planeDiscreteActualLieAction_finitelyGenerated (k : ℕ) :
    IsFinitelyGeneratedLieAction (planeDiscreteActualLieAction k) := by
  let e := generalLinearMatrixLieEquiv (I := Fin 2)
  let s : planeLie →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] 𝔤₂) := e.symm.toLieHom.comp planeLie.incl
  refine isFinitelyGeneratedLieAction_comp_split (planeDiscreteLieAction k)
    (planeTracelessProjection.comp e.toLieHom) s ?_
    (planeDiscreteLieAction_finitelyGenerated k)
  intro X
  change planeTracelessProjection (e (e.symm X.val)) = X
  rw [e.apply_symm_apply, planeTracelessProjection_val]

/-- The two-string action has the prescribed compact differential for the
orthogonal plane inside the real general linear group. -/
theorem planeDiscreteActualCompactCompatibility (k : ℕ) (hk : 0 < k) :
    SmoothCompactCompatibility
      (IG := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (IK := 𝓘(ℝ, planeOriginalPlaneCompactModel))
      planeOriginalPlaneCompact.subtype
      (planeDiscreteCompactAction k hk)
      (planeDiscreteActualLieAction k) := by
  refine ⟨contMDiff_typeAOrthogonal_subtype 0,
    planeDiscreteCompactAction_smoothLocallyFinite k hk, ?_, ?_⟩
  · intro g Z v
    let A : (ℂ ⊗[ℝ] 𝔤₂) →ₗ[ℝ] (ℂ ⊗[ℝ] 𝔤₂) :=
      TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
        (mfderiv 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
          𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
          (fun h : Matrix.GeneralLinearGroup (Fin 2) ℝ =>
            planeOriginalPlaneCompact.subtype g * h *
              (planeOriginalPlaneCompact.subtype g)⁻¹) 1).toLinearMap
    have hAdj :
        complexifiedGroupAdjoint
          (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
          planeOriginalPlaneCompact.subtype g Z = A Z := by
      induction Z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul z Y =>
          rw [complexifiedGroupAdjoint_tmul]
          simp only [A, TensorProduct.map_tmul, LinearMap.id_apply]
          congr 1
      | add Z W hZ hW => simp only [map_add, hZ, hW]
    have hc := planeDiscreteActualAction_covariant k hk g Z
    rw [hAdj] at hc
    convert congrArg (fun T : Module.End ℂ planeDiscreteCarrier => T v) hc using 1 <;>
      simp only [LinearMap.comp_apply, A] <;> rfl
  · intro S hS hs v X
    exact planeDiscreteCompactDifferential_finiteSubrepresentation k hk S hS hs v X

/-- For any fixed complexification of the inclusion of the orthogonal
plane group, the two-string module has a unique algebraic compact action
extending its orthogonal action and making it a Harish–Chandra module. -/
theorem planeDiscreteActual_unique_algebraic_action
    (A : ComplexifiedPair
      (IC := 𝓘(ℝ, planeOriginalPlaneCompactModel))
      (IG := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      planeOriginalPlaneCompact.subtype)
    (k : ℕ) (hk : 0 < k) :
    ∃! π : Representation ℂ A.K planeDiscreteCarrier,
      IsHarishChandraModule A.pair π (planeDiscreteActualLieAction k) ∧
      π.comp A.r = planeDiscreteCompactAction k hk :=
  A.harishChandra_iff_unique_action.mp
    ⟨planeDiscreteActualCompactCompatibility k hk, planeDiscreteCompactAction_admissible k hk,
      planeDiscreteActualLieAction_finitelyGenerated k⟩

end ClassicalFPP.SectionFour.RealPlane

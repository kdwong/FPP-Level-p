import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneInducedLieNaturality

/-! Transport of the normalized plane Knapp--Stein relation under an
equivalence of the inducing Harish--Chandra modules. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)

/-- Conjugating an intertwiner by the pointwise equivalence of compact
inductions preserves its normalized intertwining relation and its two
prescribed scalar identities. -/
theorem planeKnappStein_conjugate
    {D E U V : Type*}
    [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ planeOriginalPlaneCompact D}
    {τ : Representation ℂ planeOriginalPlaneCompact E}
    (a : Representation.Equiv ρ τ)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
    (ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hσ : ∀ X v, a (σ X v) = ψ X (a v))
    (m : ℕ)
    (hρ : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype
      (planeSignedFibreRepresentation ρ m)
      (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    (hτ : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype
      (planeSignedFibreRepresentation τ m)
      (ψ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    (x t : ℂ)
    (A : planeOriginalCompactInducedSpace (planeSignedFibreRepresentation ρ m) →ₗ[ℂ]
      planeOriginalCompactInducedSpace (planeSignedFibreRepresentation ρ m))
    (T : U →ₗ[ℂ]
      planeOriginalCompactInducedSpace (planeSignedFibreRepresentation ρ m))
    (j : V →ₗ[ℂ]
      planeOriginalCompactInducedSpace (planeSignedFibreRepresentation ρ m))
    (z : ℂ)
    (hA : ∀ Y, A.comp (planeNormalizedMatrixAction
      (planeSignedFibreRepresentation ρ m) σ hρ x t Y) =
      (planeOppositeNormalizedMatrixAction
        (planeSignedFibreRepresentation ρ m) σ hρ x t Y).comp A)
    (hT : A.comp T = T) (hj : A.comp j = z • j) :
    let e := (planeOriginalInductionCoefficientEquiv a m).toLinearEquiv
    ∃ B : planeOriginalCompactInducedSpace (planeSignedFibreRepresentation τ m) →ₗ[ℂ]
      planeOriginalCompactInducedSpace (planeSignedFibreRepresentation τ m),
      (∀ Y, B.comp (planeNormalizedMatrixAction
        (planeSignedFibreRepresentation τ m) ψ hτ x t Y) =
        (planeOppositeNormalizedMatrixAction
          (planeSignedFibreRepresentation τ m) ψ hτ x t Y).comp B) ∧
      B.comp (e.toLinearMap.comp T) = e.toLinearMap.comp T ∧
      B.comp (e.toLinearMap.comp j) = z • (e.toLinearMap.comp j) := by
  let e := (planeOriginalInductionCoefficientEquiv a m).toLinearEquiv
  let B := e.toLinearMap.comp (A.comp e.symm.toLinearMap)
  obtain ⟨hn, ho⟩ :=
    planeNormalizedAndOppositeMatrixAction_natural a σ ψ hσ m hρ hτ
  refine ⟨B, ?_, ?_, ?_⟩
  · intro Y
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    have hnv := hn x t Y v
    have hov := ho x t Y (A v)
    have hAv := DFunLike.congr_fun (hA Y) v
    change e (planeNormalizedMatrixAction
      (planeSignedFibreRepresentation ρ m) σ hρ x t Y v) =
      planeNormalizedMatrixAction
        (planeSignedFibreRepresentation τ m) ψ hτ x t Y (e v) at hnv
    change e (planeOppositeNormalizedMatrixAction
      (planeSignedFibreRepresentation ρ m) σ hρ x t Y (A v)) =
      planeOppositeNormalizedMatrixAction
        (planeSignedFibreRepresentation τ m) ψ hτ x t Y (e (A v)) at hov
    change A (planeNormalizedMatrixAction
      (planeSignedFibreRepresentation ρ m) σ hρ x t Y v) =
      planeOppositeNormalizedMatrixAction
        (planeSignedFibreRepresentation ρ m) σ hρ x t Y (A v) at hAv
    calc
      B (planeNormalizedMatrixAction
          (planeSignedFibreRepresentation τ m) ψ hτ x t Y (e v)) =
        e (A (planeNormalizedMatrixAction
          (planeSignedFibreRepresentation ρ m) σ hρ x t Y v)) := by
            rw [← hnv]
            change e (A (e.symm (e (planeNormalizedMatrixAction
              (planeSignedFibreRepresentation ρ m) σ hρ x t Y v)))) = _
            rw [e.symm_apply_apply]
      _ = e (planeOppositeNormalizedMatrixAction
          (planeSignedFibreRepresentation ρ m) σ hρ x t Y (A v)) := by
            exact congrArg e hAv
      _ = planeOppositeNormalizedMatrixAction
          (planeSignedFibreRepresentation τ m) ψ hτ x t Y (e (A v)) := hov
      _ = planeOppositeNormalizedMatrixAction
          (planeSignedFibreRepresentation τ m) ψ hτ x t Y (B (e v)) := by
            change _ = planeOppositeNormalizedMatrixAction
              (planeSignedFibreRepresentation τ m) ψ hτ x t Y
                (e (A (e.symm (e v))))
            rw [e.symm_apply_apply]
  · apply LinearMap.ext
    intro u
    have hu := DFunLike.congr_fun hT u
    change e (A (e.symm (e (T u)))) = e (T u)
    rw [e.symm_apply_apply]
    exact congrArg e hu
  · apply LinearMap.ext
    intro v
    have hv := DFunLike.congr_fun hj v
    have hv' : A (j v) = z • j v := by
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply] using hv
    change e (A (e.symm (e (j v)))) = z • e (j v)
    rw [e.symm_apply_apply]
    simpa only [map_smul] using congrArg e hv'

end ClassicalFPP.SectionFour.RealPlane

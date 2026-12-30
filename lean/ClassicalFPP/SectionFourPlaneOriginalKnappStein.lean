import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneKnappSteinTransport
import ClassicalFPP.SectionFourPlaneKnappSteinTransition

/-! The published normalized Knapp--Stein characterization on an arbitrary
original plane discrete series, transferred from the two-string realization. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)

/-- For every irreducible original plane Harish--Chandra module with lowest
absolute circle weight `k`, the normalized Knapp--Stein operator supplied
by the cited characterization has the same transition scalar as in the
two-string realization. The source and target compact embeddings are
independent of the split parameters. -/
theorem planeKnappStein_original_transition_of_lowest_circle
    (hPlaneIntegral : NormalizedPlaneIntertwinerStatement)
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    [IsSimpleModule (jointActionAlgebra ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
    (k : ℕ) (hk : 2 ≤ k)
    (hlow : HasLowestPlaneCircleWeight (D := D) k)
    (m : ℕ) :
    let W := planeVkWitness k
    letI : AddCommGroup W.constituent.toSubmodule :=
      { (Submodule.addCommGroup W.constituent.toSubmodule) with
        toAddCommMonoid := Submodule.addCommMonoid W.constituent.toSubmodule }
    letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := W.finite
    letI : Module.Finite ℂ W.constituent.toSubmodule := inferInstance
    let τ := planeVk k
    let hτ := planeRestrictedSmooth k W.ambient W.finite W.smooth W.constituent
    letI : LieRingModule compactLie W.constituent.toSubmodule :=
      LieRingModule.compLieHom W.constituent.toSubmodule (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie W.constituent.toSubmodule :=
      LieModule.compLieHom W.constituent.toSubmodule (planeCompactDifferential τ hτ)
    let ρₘ := planeSignedFibreRepresentation ρ m
    let σ := planeUntwistedAction (D := D)
    let hρₘ := planeSignedFibre_compactCompatibility ρ σ m h
    let πₘ := planeOriginalSpecialOrthogonalInduction ρₘ
    ∃ (U : Set ℂ) (T : τ.IntertwiningMap πₘ)
      (j : (planeTargetRepresentation τ hτ
        (planeCompactDifferential_real τ hτ) k W.highest).IntertwiningMap πₘ),
      IsOpen U ∧ U.Nonempty ∧ T ≠ 0 ∧ j ≠ 0 ∧
      ∀ (x t : ℂ), x - t ∈ U →
        x - t + ((k : ℂ) + 1) / 2 ≠ 0 →
        ∃ B : planeOriginalCompactInducedSpace ρₘ →ₗ[ℂ]
            planeOriginalCompactInducedSpace ρₘ,
          (∀ Y, B.comp (planeNormalizedMatrixAction ρₘ σ hρₘ x t Y) =
            (planeOppositeNormalizedMatrixAction ρₘ σ hρₘ x t Y).comp B) ∧
          B.comp T.toLinearMap = T.toLinearMap ∧
          B.comp j.toLinearMap =
            ((x - t - ((k : ℂ) + 1) / 2) /
              (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  let ρ₀ := planeDiscreteCompactAction k (by omega : 0 < k)
  let σ₀ := planeUntwistedAction (D := planeDiscreteCarrier)
  let σ := planeUntwistedAction (D := D)
  let W := planeVkWitness k
  letI : AddCommGroup W.constituent.toSubmodule :=
    { (Submodule.addCommGroup W.constituent.toSubmodule) with
      toAddCommMonoid := Submodule.addCommMonoid W.constituent.toSubmodule }
  letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := W.finite
  letI : Module.Finite ℂ W.constituent.toSubmodule := inferInstance
  let τ := planeVk k
  let hτ := planeRestrictedSmooth k W.ambient W.finite W.smooth W.constituent
  letI : LieRingModule compactLie W.constituent.toSubmodule :=
    LieRingModule.compLieHom W.constituent.toSubmodule (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie W.constituent.toSubmodule :=
    LieModule.compLieHom W.constituent.toSubmodule (planeCompactDifferential τ hτ)
  let ρ₀ₘ := planeSignedFibreRepresentation ρ₀ m
  let ρₘ := planeSignedFibreRepresentation ρ m
  let π₀ₘ := planeOriginalSpecialOrthogonalInduction ρ₀ₘ
  let πₘ := planeOriginalSpecialOrthogonalInduction ρₘ
  let h₀ₘ := planeSignedFibre_compactCompatibility ρ₀ σ₀ m
    (planeDiscreteUntwistedCompactCompatibility k (by omega : 0 < k))
  let hρₘ := planeSignedFibre_compactCompatibility ρ σ m h
  obtain ⟨e₀, he₀⟩ := exists_planeDiscreteGroupLieEquiv_of_lowest_circle ρ h k hk hlow
  let a₀ : Representation.Equiv ρ₀ ρ :=
    Representation.Equiv.mk e₀.toLinearEquiv (by
      intro g
      apply LinearMap.ext
      intro v
      exact he₀ g v)
  have hσ (X : Matrix (Fin 2) (Fin 2) ℂ) (v : planeDiscreteCarrier) :
      a₀ (σ₀ X v) = σ X (a₀ v) :=
    e₀.map_lie (planeTracelessProjection X) v
  let E := planeOriginalInductionCoefficientEquiv a₀ m
  let E_SO : Representation.Equiv π₀ₘ πₘ :=
    Representation.Equiv.mk E.toLinearEquiv (by
      intro g
      exact E.isIntertwining' (planeOriginalCompactEquiv g))
  obtain ⟨T₀, j₀, _, _, hT₀, _, hj₀, _, htrans⟩ :=
    planeDiscrete_fixedVk_transition m k hk
  obtain ⟨U, _, hU, hUzero, _, _, hKS⟩ :=
    hPlaneIntegral m k hk
  let T : τ.IntertwiningMap πₘ := E_SO.toIntertwiningMap.comp T₀
  let j : (planeTargetRepresentation τ hτ
      (planeCompactDifferential_real τ hτ) k W.highest).IntertwiningMap πₘ :=
    E_SO.toIntertwiningMap.comp j₀
  have hT : T ≠ 0 := by
    intro hz
    apply hT₀
    apply DFunLike.ext
    intro v
    apply E_SO.injective
    simpa [T] using DFunLike.congr_fun hz v
  have hj : j ≠ 0 := by
    intro hz
    apply hj₀
    apply DFunLike.ext
    intro v
    have hv := DFunLike.congr_fun hz v
    change E_SO (j₀ v) = 0 at hv
    exact E_SO.injective (by simpa using hv)
  refine ⟨U, T, j, hU, ⟨0, hUzero⟩, hT, hj, ?_⟩
  intro x t hu hden
  obtain ⟨A, hA, hAT, _⟩ := hKS x t hu T₀ hT₀ j₀ hj₀
  have hAj := htrans x t A hA hAT hden
  obtain ⟨B, hB, hBT, hBj⟩ :=
    planeKnappStein_conjugate (U := W.constituent.toSubmodule)
      (V := targetSubmodule (k : ℂ) W.highest) a₀ σ₀ σ hσ m h₀ₘ hρₘ
      x t A T₀.toLinearMap j₀.toLinearMap
      ((x - t - ((k : ℂ) + 1) / 2) /
        (x - t + ((k : ℂ) + 1) / 2)) hA hAT hAj
  exact ⟨B, hB, hBT, hBj⟩

end ClassicalFPP.SectionFour.RealPlane

import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneInverseTransposeEquiv

/-! The reflected plane-and-line exchange for the fixed inducing datum,
transported by inverse transpose on the plane. Both the derived action
and the determinant exponent are transformed. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)

/-- The inverse-transpose plane orientation has split parameter `x+t`.
The two compact embeddings are fixed independently of both parameters. -/
theorem planeKnappStein_original_reflected_transition_of_lowest_circle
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
    let σθ := σ.comp (negativeTransposeLieEquiv 2).toLieHom
    let hρₘ := planeSignedFibre_compactCompatibility ρ σθ m
      (planeOriginalCompactCompatibility_contragredient ρ σ h)
    let πₘ := planeOriginalSpecialOrthogonalInduction ρₘ
    ∃ (U : Set ℂ) (T : τ.IntertwiningMap πₘ)
      (j : (planeTargetRepresentation τ hτ
        (planeCompactDifferential_real τ hτ) k W.highest).IntertwiningMap πₘ),
      IsOpen U ∧ U.Nonempty ∧ T ≠ 0 ∧ j ≠ 0 ∧
      ∀ (x t : ℂ), x + t ∈ U →
        x + t + ((k : ℂ) + 1) / 2 ≠ 0 →
        ∃ B : planeOriginalCompactInducedSpace ρₘ →ₗ[ℂ]
            planeOriginalCompactInducedSpace ρₘ,
          (∀ Y, B.comp (planeNormalizedMatrixAction ρₘ σθ hρₘ x (-t) Y) =
            (planeOppositeNormalizedMatrixAction ρₘ σθ hρₘ x (-t) Y).comp B) ∧
          B.comp T.toLinearMap = T.toLinearMap ∧
          B.comp j.toLinearMap =
            ((x + t - ((k : ℂ) + 1) / 2) /
              (x + t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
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
  let σθ := σ.comp (negativeTransposeLieEquiv 2).toLieHom
  let hρₘ := planeSignedFibre_compactCompatibility ρ σ m h
  let hθρₘ := planeSignedFibre_compactCompatibility ρ σθ m
    (planeOriginalCompactCompatibility_contragredient ρ σ h)
  let πₘ := planeOriginalSpecialOrthogonalInduction ρₘ
  obtain ⟨e, he⟩ := exists_planeOriginalInverseTransposeEquiv ρ h k hk hlow
  let E := planeOriginalInductionCoefficientEquiv e m
  let E_SO : Representation.Equiv πₘ πₘ :=
    Representation.Equiv.mk E.toLinearEquiv (by
      intro g
      exact E.isIntertwining' (planeOriginalCompactEquiv g))
  obtain ⟨U, T₀, j₀, hU, hUn, hT₀, hj₀, hKS⟩ :=
    planeKnappStein_original_transition_of_lowest_circle (hPlaneIntegral := hPlaneIntegral) ρ h k hk hlow m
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
  refine ⟨U, T, j, hU, hUn, hT, hj, ?_⟩
  intro x t hu hden
  have hu' : x - (-t) ∈ U := by simpa only [sub_neg_eq_add] using hu
  have hden' : x - (-t) + ((k : ℂ) + 1) / 2 ≠ 0 := by
    simpa only [sub_neg_eq_add] using hden
  obtain ⟨A, hA, hAT, hAj⟩ := hKS x (-t) hu' hden'
  obtain ⟨B, hB, hBT, hBj⟩ := planeKnappStein_conjugate
    (U := W.constituent.toSubmodule) (V := targetSubmodule (k : ℂ) W.highest)
    e σ σθ he m hρₘ hθρₘ x (-t) A T₀.toLinearMap j₀.toLinearMap
    ((x - (-t) - ((k : ℂ) + 1) / 2) / (x - (-t) + ((k : ℂ) + 1) / 2))
    hA hAT hAj
  refine ⟨B, hB, hBT, ?_⟩
  change B.comp j.toLinearMap =
    ((x - (-t) - ((k : ℂ) + 1) / 2) /
      (x - (-t) + ((k : ℂ) + 1) / 2)) • j.toLinearMap at hBj
  simpa only [sub_neg_eq_add] using hBj

end ClassicalFPP.SectionFour.RealPlane

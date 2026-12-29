import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneOriginalActions

/-! The real-plane transition for normalized induction on the actual compact space. -/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance normalizedTransitionReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance normalizedTransitionTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)

variable {U D : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  (ρ : Representation ℂ planeOriginalPlaneCompact D)
  (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
    planeOriginalPlaneCompact.subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  [Representation.IsIrreducible τ]

local notation "W" => planeOriginalCompactInducedSpace ρ
local notation "π" => planeOriginalSpecialOrthogonalInduction ρ
local notation "ε" => planeOriginalCompactEvaluation ρ
local notation "Γ₊" => planeNormalizedMatrixAction ρ (planeUntwistedAction (D := D)) h
local notation "Γ₋" => planeOppositeNormalizedMatrixAction ρ (planeUntwistedAction (D := D)) h

/-- Identity evaluation determines an entire compact intertwiner in the
original induced representation. -/
theorem planeOriginalCompactEvaluation_intertwiner_injective
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (η : Representation ℂ planeCompactGroup V) :
    Function.Injective (fun F : η.IntertwiningMap π ↦ (ε).comp F.toLinearMap) := by
  intro F G hFG
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply planeOriginalCompactEvaluation_separates ρ
  intro g
  have hg := LinearMap.congr_fun hFG (η g v)
  change ε (F (η g v)) = ε (G (η g v)) at hg
  rw [F.isIntertwining, G.isIntertwining] at hg
  rw [map_sub, map_sub]
  exact sub_eq_zero.mpr hg

/-- For the actual normalized induced actions, a prescribed nonzero source
intertwiner determines a nonzero target intertwiner and the scalar
`(x-t-(k+1)/2)/(x-t+(k+1)/2)`. All parabolic evaluation, compact covariance,
and compact differentiation identities are consequences of actual induction. -/
theorem real_plane_exchange_normalized_induction :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    ∀ (T : τ.IntertwiningMap π) (k : ℕ) (hk : 2 ≤ k) (v : U)
      (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
      (hv : ε (T v) ≠ 0) (vp vm : D)
      (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
      (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
      (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
      (x t : ℂ) (A : W →ₗ[ℂ] W)
      (hA : ∀ Y, A.comp (Γ₊ x t Y) = (Γ₋ x t Y).comp A)
      (hT : A.comp T.toLinearMap = T.toLinearMap)
      (hregular : x - t + ((k : ℂ) + 1) / 2 ≠ 0),
    ∃ j : (planeTargetRepresentation τ hτ (planeCompactDifferential_real τ hτ) k v).IntertwiningMap π,
      j ≠ 0 ∧
      (∀ z, ε (j z) = detectionEvaluation ((ε).comp T.toLinearMap) z.val) ∧
      A.comp j.toLinearMap =
        ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule.IsIrreducible ℂ compactLie U := planeCompactDifferential_irreducible τ hτ
  intro T k hk v P hv vp vm Pp Pm hgen x t A hA hT hregular
  apply real_plane_exchange_representation π ε
    (fun s r hsr ↦ by
      apply sub_eq_zero.mp
      apply planeOriginalCompactEvaluation_separates ρ
      intro g
      rw [map_sub, map_sub, hsr, sub_self])
    planeSourceRepresentation τ (Γ₊ x t) (Γ₋ x t) T x t
    (planeNormalizedMatrixAction_evaluation ρ _ h x t)
    (planeOppositeNormalizedMatrixAction_evaluation ρ _ h x t)
    (planeNormalizedMatrixAction_source ρ _ h τ hτ T x t)
    (planeOppositeNormalizedMatrixAction_source ρ _ h τ hτ T x t)
    (planeNormalizedMatrixAction_covariant ρ _ h x t)
    (planeOppositeNormalizedMatrixAction_covariant ρ _ h x t)
    k hk v P hv vp vm Pp Pm hgen
    (planeTargetRepresentation τ hτ (planeCompactDifferential_real τ hτ) k v)
    (planeTargetRepresentation_val τ hτ (planeCompactDifferential_real τ hτ) k v)
    A hA hT hregular

/-- A single nonzero target intertwiner, chosen before the parameters,
has the transition scalar for every normalized intertwiner and every
regular parameter. -/
theorem real_plane_exchange_normalized_induction_uniform :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    ∀ (T : τ.IntertwiningMap π) (k : ℕ) (hk : 2 ≤ k) (v : U)
      (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
      (hv : ε (T v) ≠ 0) (vp vm : D)
      (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
      (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
      (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤),
    ∃ j : (planeTargetRepresentation τ hτ (planeCompactDifferential_real τ hτ) k v).IntertwiningMap π,
      j ≠ 0 ∧
      (∀ z, ε (j z) = detectionEvaluation ((ε).comp T.toLinearMap) z.val) ∧
      ∀ (x t : ℂ) (A : W →ₗ[ℂ] W),
        (∀ Y, A.comp (Γ₊ x t Y) = (Γ₋ x t Y).comp A) →
        A.comp T.toLinearMap = T.toLinearMap →
        x - t + ((k : ℂ) + 1) / 2 ≠ 0 →
        A.comp j.toLinearMap =
          ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule.IsIrreducible ℂ compactLie U := planeCompactDifferential_irreducible τ hτ
  intro T k hk v P hv vp vm Pp Pm hgen
  let κ := ((k : ℂ) + 1) / 2
  let x₀ := 1 - κ
  let η := planeTargetRepresentation τ hτ (planeCompactDifferential_real τ hτ) k v
  let j := planeRepresentationTargetMap π planeSourceRepresentation τ (Γ₊ x₀ 0) T
    (planeNormalizedMatrixAction_covariant ρ _ h x₀ 0) k v η
    (planeTargetRepresentation_val τ hτ (planeCompactDifferential_real τ hτ) k v)
  have hk0 : 0 < k := by omega
  have hb := planeInducedAction_on_target (Γ₊ x₀ 0) ε T.toLinearMap x₀ 0
    (planeNormalizedMatrixAction_evaluation ρ _ h x₀ 0)
    (planeNormalizedMatrixAction_source ρ _ h τ hτ T x₀ 0)
    k hk0 v P hv vp vm Pp Pm hgen
  have hj (z : targetSubmodule (k : ℂ) v) :
      ε (j z) = detectionEvaluation ((ε).comp T.toLinearMap) z.val := by
    have hz := LinearMap.congr_fun hb z
    change ε (j z) = (x₀ - 0 + κ) • detectionEvaluation ((ε).comp T.toLinearMap) z.val at hz
    have hc : x₀ - 0 + κ = 1 := by dsimp [x₀]; ring
    simpa only [hc, one_smul] using hz
  refine ⟨j, ?_, hj, ?_⟩
  · obtain ⟨z, hz, he⟩ := targetSubmodule_evaluation_ne_zero ((ε).comp T.toLinearMap)
      (k := (k : ℂ)) (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk0)) v hv
    intro hj0
    have hc := hj ⟨z, hz⟩
    rw [hj0] at hc
    exact he (hc.symm.trans (map_zero ε))
  · intro x t A hA hT hregular
    obtain ⟨j', _, hj', hAj'⟩ := real_plane_exchange_normalized_induction ρ h τ hτ
      T k hk v P hv vp vm Pp Pm hgen x t A hA hT hregular
    have hej : (ε).comp j'.toLinearMap = (ε).comp j.toLinearMap := by
      apply LinearMap.ext
      intro z
      exact (hj' z).trans (hj z).symm
    have he : j' = j := by
      apply planeOriginalCompactEvaluation_intertwiner_injective
        (V := targetSubmodule (k : ℂ) v) (ρ := ρ) (η := η)
      exact hej
    rwa [he] at hAj'

end ClassicalFPP.SectionFour.RealPlane

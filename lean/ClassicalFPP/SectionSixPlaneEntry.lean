import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneCanonicalTransition

/-! The normalized plane-and-line factor of the orthogonal long intertwiner. -/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
  ClassicalFPP.SectionFour ClassicalFPP.SectionFour.RealPlane
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance planeReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance planeTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

variable {D : Type} [AddCommGroup D] [Module ℂ D]
  [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  (ρ : Representation ℂ planeOriginalPlaneCompact D)
  (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
    planeOriginalPlaneCompact.subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
  [IsSimpleModule (jointActionAlgebra ρ ((planeUntwistedAction (D := D)).comp
    (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
  (m k : ℕ) (hk : 2 ≤ k) (hlow : HasLowestPlaneCircleWeight (D := D) k)

local notation "ρₘ" => planeSignedFibreRepresentation ρ m
local notation "hₘ" => planeSignedFibre_compactCompatibility ρ (planeUntwistedAction (D := D)) m h
local notation "Wₘ" => planeOriginalCompactInducedSpace ρₘ
local notation "Γ₊ₘ" => planeNormalizedMatrixAction ρₘ (planeUntwistedAction (D := D)) hₘ
local notation "Γ₋ₘ" => planeOppositeNormalizedMatrixAction ρₘ (planeUntwistedAction (D := D)) hₘ

include hk hlow in
/-- In the signed plane induction the two compact subspaces may be
chosen before both split parameters. This is the real-plane exchange
of Section 4 on the original discrete-series module. -/
theorem plane_subspaces :
    ∃ S : Submodule ℂ (Wₘ) × Submodule ℂ (Wₘ), S.1 ≠ ⊥ ∧ S.2 ≠ ⊥ ∧
      ∀ (x t : ℂ) (A : Module.End ℂ (Wₘ)),
        (∀ Y, A.comp (Γ₊ₘ x t Y) = (Γ₋ₘ x t Y).comp A) →
        (∀ v ∈ S.1, A v = v) →
        x - t + ((k : ℂ) + 1) / 2 ≠ 0 →
        ∀ v ∈ S.2, A v =
          ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • v := by
  obtain ⟨R, hS, hs, Q, hQ, hdim, v, hv, T, j, _, _, hT, _, hj, _, hA⟩ :=
    real_plane_exchange_constructed_compact_signed ρ h m k hk hlow
  refine ⟨(T.toLinearMap.range, j.toLinearMap.range), ?_, ?_, ?_⟩
  · intro he
    exact hT (IntertwiningMap.ext (LinearMap.range_eq_bot.mp he))
  · intro he
    exact hj (IntertwiningMap.ext (LinearMap.range_eq_bot.mp he))
  · intro x t A ha hnorm hu y hy
    obtain ⟨u, rfl⟩ := hy
    have ht : A.comp T.toLinearMap = T.toLinearMap :=
      LinearMap.ext fun z ↦ hnorm _ ⟨z, rfl⟩
    exact LinearMap.congr_fun (hA x t A ha ht hu) u

/-- A coefficient on the second compact summand of the normalized
plane exchange. Only Lie intertwining and normalization on the first
summand are required. -/
inductive PlaneEntry (k : ℕ) (u b c : ℂ) : Prop where
  | mk {D : Type} [AddCommGroup D] [Module ℂ D]
      [LieRingModule planeLie D] [LieModule ℂ planeLie D]
      (ρ : Representation ℂ planeOriginalPlaneCompact D)
      (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
        planeOriginalPlaneCompact.subtype ρ
        ((planeUntwistedAction (D := D)).comp
          (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
      [IsSimpleModule (jointActionAlgebra ρ ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
      (m : ℕ) (hk : 2 ≤ k) (hlow : HasLowestPlaneCircleWeight (D := D) k)
      (x t : ℂ) (he : x - t = u)
      (A : Module.End ℂ (planeOriginalCompactInducedSpace (planeSignedFibreRepresentation ρ m)))
      (ha : ∀ Y, A.comp (planeNormalizedMatrixAction (planeSignedFibreRepresentation ρ m)
        (planeUntwistedAction (D := D)) (planeSignedFibre_compactCompatibility ρ
          (planeUntwistedAction (D := D)) m h) x t Y) =
        (planeOppositeNormalizedMatrixAction (planeSignedFibreRepresentation ρ m)
          (planeUntwistedAction (D := D)) (planeSignedFibre_compactCompatibility ρ
            (planeUntwistedAction (D := D)) m h) x t Y).comp A)
      (hnorm : ∀ v ∈ (plane_subspaces ρ h m k hk hlow).choose.1, A v = v)
      (v : planeOriginalCompactInducedSpace (planeSignedFibreRepresentation ρ m))
      (hv : v ∈ (plane_subspaces ρ h m k hk hlow).choose.2) (hne : v ≠ 0)
      (hc : A (b • v) = c • v)

theorem PlaneEntry.coefficient {k : ℕ} {u b c : ℂ} (F : PlaneEntry k u b c)
    (hu : u + ((k : ℂ) + 1) / 2 ≠ 0) :
    (u + ((k : ℂ) + 1) / 2) * c = (u - ((k : ℂ) + 1) / 2) * b := by
  cases F with
  | mk ρ h m hk hlow x t he A ha hnorm v hv hne hc =>
    subst u
    have hs := (plane_subspaces ρ h m k hk hlow).choose_spec.2.2 x t A ha hnorm hu v hv
    rw [map_smul, hs, smul_smul] at hc
    have he := smul_left_injective ℂ hne hc
    rw [← mul_div_assoc, div_eq_iff hu] at he
    exact (mul_comm _ c).trans (he.symm.trans (mul_comm b _))

end ClassicalFPP.SectionSix

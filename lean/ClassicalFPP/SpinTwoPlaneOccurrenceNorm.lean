import ClassicalFPP.SpinTwoPlaneNorm
import ClassicalFPP.CompactCircleOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix Module Representation RealCoveringGroup
open Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold BigOperators Matrix.Norms.Operator

namespace ClassicalFPP.SpinClifford

attribute [local instance] LieRing.ofAssociativeRing
  canonicalComplexRealModule canonicalComplexScalarTower

variable {n : ℕ} {L V : Type*} [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [T2Space L] [ConnectedSpace L]
  [TopologicalSpace (CliffordAlgebra (realForm (Fin (n + 1))))]
  [IsModuleTopology ℝ (CliffordAlgebra (realForm (Fin (n + 1))))]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  [AddCommGroup V] [Module ℂ V]
  (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V) [IsIrreducible ρ]
  (hρ : IsCompactSpinSmooth C hp hV ρ)
  (E : L ≃ₜ* compactSpin (Fin (n + 1)))
  (hz : (E C.z : CliffordAlgebra (realForm (Fin (n + 1)))) = -1)
  (hx : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (realForm (Fin (n + 1))) (E g) : Module.End ℝ (Fin (n + 1) → ℝ)))
  (hg : C.IsGenuine ρ)
  (Ξ : TypeBRightCompactRowCoordinates C hp) (weight : Fin ((n + 1) / 2) → ℂ)
  (H : HasCompactSpinHighestWeight C hp hV ρ hρ Ξ weight)

include hz hx hg H

local notation "r" => ((n + 1) / 2)

/-- The actual compact occurrence supplies the nonzero fibre map and its differentiated circle relation. -/
theorem genuine_twoPlane_norm_of_compact_occurrence
    (hodd : Odd (n + 1)) (hr : 1 ≤ r)
    (k : ℕ) (hk : 2 ≤ k) (hkr : k ≤ 2 * r + 1) (t : ℝ)
    {M K Y EM HM : Type*} [Group M] [Group K]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM)
    [TopologicalSpace M] [ChartedSpace HM M] [LieGroup IM ∞ M]
    [AddCommGroup Y] [Module ℂ Y]
    (i : M →* K) (τ : Representation ℂ K V) (σ : Representation ℂ M Y)
    (hτ : IsSmoothFiniteRepresentation (I := IM) hV (τ.comp i))
    (hσ : IsSmoothLocallyFinite (I := IM) σ)
    (T : IntertwiningMap τ (coind i σ)) (hT : T ≠ 0)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) IM ∞ γ) (hγ₀ : γ 0 = 1)
    (c : ℝ → ℂ) (hc₀ : c 0 = 1) (hc : HasDerivAt c (-Complex.I * (t : ℂ)) 0)
    (he : ∀ s v, τ (i (γ s)) v =
      c s • ρ (typeACoveredCompactPlaneRotation C hp (Ξ.e ⟨0, hr⟩) s) v)
    (hlower : ∀ u,
      (Complex.I • smoothLocallyFiniteDifferential hσ (rootCompactGenerator γ hγ₀)).HasEigenvalue u →
        (k : ℝ) ≤ |u.re|) :
    (∑ j : Fin r, (1 / 2 + twiceCompactRho true j) ^ 2) + ((k : ℝ) - 1 / 2) ^ 2 ≤
      (∑ j : Fin r, ((weight j).re + twiceCompactRho true j) ^ 2) + t ^ 2 := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  obtain ⟨φ, hφ, _, hφD⟩ := CompactSections.exists_evaluation_circle_relation IM _
    i hV τ ρ σ hτ hρ hσ T hT γ
    (typeACoveredCompactPlaneRotation C hp (Ξ.e ⟨0, hr⟩)) hγ
    (contMDiff_typeACoveredCompactPlaneRotation C hp (Ξ.e ⟨0, hr⟩)) hγ₀
    (typeACoveredCompactPlaneRotation_zero C hp (Ξ.e ⟨0, hr⟩)) c hc₀ t hc he
  exact genuine_twoPlane_norm_of_inducing_spectrum C hp hV ρ hρ E hz hx hg Ξ weight H
    hodd hr k hk hkr t _ φ hφ hφD hlower

/-- For a character times the original odd compact representation, the circle action
identity follows from the actual second projection of the subgroup inclusion. -/
theorem genuine_twoPlane_norm_of_product_occurrence
    (hodd : Odd (n + 1)) (hr : 1 ≤ r)
    (k : ℕ) (hk : 2 ≤ k) (hkr : k ≤ 2 * r + 1) (t : ℝ)
    {M K Y EM HM : Type*} [Group M] [Group K]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM)
    [TopologicalSpace M] [ChartedSpace HM M] [LieGroup IM ∞ M]
    [AddCommGroup Y] [Module ℂ Y]
    (i : M →* K × L) (χ : K →* ℂˣ) (σ : Representation ℂ M Y)
    (hτ : IsSmoothFiniteRepresentation (I := IM) hV
      ((scalarCharacterTwist (χ.comp (MonoidHom.fst K L))
        (ρ.comp (MonoidHom.snd K L))).comp i))
    (hσ : IsSmoothLocallyFinite (I := IM) σ)
    (T : IntertwiningMap
      (scalarCharacterTwist (χ.comp (MonoidHom.fst K L)) (ρ.comp (MonoidHom.snd K L)))
      (coind i σ)) (hT : T ≠ 0)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) IM ∞ γ) (hγ₀ : γ 0 = 1)
    (hc : HasDerivAt (fun s ↦ (χ (i (γ s)).1 : ℂ)) (-Complex.I * (t : ℂ)) 0)
    (hplane : ∀ s, (i (γ s)).2 = typeACoveredCompactPlaneRotation C hp (Ξ.e ⟨0, hr⟩) s)
    (hlower : ∀ u,
      (Complex.I • smoothLocallyFiniteDifferential hσ (rootCompactGenerator γ hγ₀)).HasEigenvalue u →
        (k : ℝ) ≤ |u.re|) :
    (∑ j : Fin r, (1 / 2 + twiceCompactRho true j) ^ 2) + ((k : ℝ) - 1 / 2) ^ 2 ≤
      (∑ j : Fin r, ((weight j).re + twiceCompactRho true j) ^ 2) + t ^ 2 := by
  apply genuine_twoPlane_norm_of_compact_occurrence C hp hV ρ hρ E hz hx hg Ξ weight H
    hodd hr k hk hkr t IM i _ σ hτ hσ T hT γ hγ hγ₀
    (fun s ↦ (χ (i (γ s)).1 : ℂ)) (by simp [hγ₀]) hc _ hlower
  intro s v
  change (χ (i (γ s)).1 : ℂ) • ρ (i (γ s)).2 v = _
  rw [hplane s]

end ClassicalFPP.SpinClifford

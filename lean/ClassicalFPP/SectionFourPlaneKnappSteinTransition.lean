import ClassicalFPP.SectionFourPlaneDiscreteSeriesTransition
import ClassicalFPP.MeromorphicOpenAgreement

/-!
The plane-and-line transition from the Knapp--Stein intertwining theorem.

The analytic existence of the operator is recorded as one external input.
Knapp and Stein, *Intertwining Operators for Semisimple Groups, II*,
Invent. Math. **60** (1980), Theorem 6.6 and Proposition 7.1, construct
the standard operator for associated parabolics with irreducible unitary
Levi representation and establish its group intertwining identity.
Their Lemma 8.3 gives a meromorphic inverse.  The multiplicity-one
source type permits normalization to the identity on that type on a
nonempty open set of regular parameters.  The positive scalar center
is restored after applying their theorem to the determinant-one-modulus
subgroup of `GL(3, ℝ)`.
-/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley Topology

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The specialization of the Knapp--Stein existence and intertwining theorem
to the two-string discrete-series plane and a real line.  The open set is a
set of parameters at which the operator is regular and its scalar on the
source type is nonzero.  The theorem does not prescribe its scalar on any
other compact type. -/
def NormalizedPlaneIntertwinerStatement : Prop :=
  ∀ (m k : ℕ) (hk : 2 ≤ k),
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    let ρ := planeDiscreteCompactAction k (by omega : 0 < k)
    let h := planeDiscreteUntwistedCompactCompatibility k (by omega : 0 < k)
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
    let πₘ := planeOriginalSpecialOrthogonalInduction ρₘ
    ∃ (U : Set ℂ) (a : ℂ → ℂ), IsOpen U ∧ (0 : ℂ) ∈ U ∧
      (∀ z ∈ U, z + ((k : ℂ) + 1) / 2 ≠ 0) ∧
      MeromorphicOn a Set.univ ∧
      ∀ (x t : ℂ) (_hu : x - t ∈ U)
        (T : τ.IntertwiningMap πₘ) (_hT : T ≠ 0)
        (j : (planeTargetRepresentation τ hτ
          (planeCompactDifferential_real τ hτ) k W.highest).IntertwiningMap πₘ)
        (_hj : j ≠ 0),
        ∃ A : planeOriginalCompactInducedSpace ρₘ →ₗ[ℂ]
            planeOriginalCompactInducedSpace ρₘ,
          (∀ Y, A.comp
            (planeNormalizedMatrixAction ρₘ
              (planeUntwistedAction (D := planeDiscreteCarrier))
              (planeSignedFibre_compactCompatibility ρ
                (planeUntwistedAction (D := planeDiscreteCarrier)) m h) x t Y) =
            (planeOppositeNormalizedMatrixAction ρₘ
              (planeUntwistedAction (D := planeDiscreteCarrier))
              (planeSignedFibre_compactCompatibility ρ
                (planeUntwistedAction (D := planeDiscreteCarrier)) m h) x t Y).comp A) ∧
          A.comp T.toLinearMap = T.toLinearMap ∧
          A.comp j.toLinearMap = a (x - t) • j.toLinearMap

/-- On every regular parameter in the nonempty open set supplied by the
Knapp--Stein theorem, the normalized operator has the plane-and-line
transition scalar `(x-t-(k+1)/2)/(x-t+(k+1)/2)`.  The target type and its
nonzero inclusion are constructed, rather than assumed. -/
theorem planeKnappStein_Vk_transition
    (hPlaneIntegral : NormalizedPlaneIntertwinerStatement)
    (m k : ℕ) (hk : 2 ≤ k) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    let ρ := planeDiscreteCompactAction k (by omega : 0 < k)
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
    let πₘ := planeOriginalSpecialOrthogonalInduction ρₘ
    let εₘ := planeOriginalCompactEvaluation ρₘ
    ∃ (U : Set ℂ) (T : τ.IntertwiningMap πₘ)
      (j : (planeTargetRepresentation τ hτ
        (planeCompactDifferential_real τ hτ) k W.highest).IntertwiningMap πₘ),
      IsOpen U ∧ U.Nonempty ∧ T ≠ 0 ∧ j ≠ 0 ∧
      εₘ (T W.highest) ≠ 0 ∧
      ∀ (x t : ℂ), x - t ∈ U →
        x - t + ((k : ℂ) + 1) / 2 ≠ 0 →
        ∃ A : planeOriginalCompactInducedSpace ρₘ →ₗ[ℂ]
            planeOriginalCompactInducedSpace ρₘ,
          A.comp T.toLinearMap = T.toLinearMap ∧
          A.comp j.toLinearMap =
            ((x - t - ((k : ℂ) + 1) / 2) /
              (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  let ρ := planeDiscreteCompactAction k (by omega : 0 < k)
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
  let πₘ := planeOriginalSpecialOrthogonalInduction ρₘ
  let εₘ := planeOriginalCompactEvaluation ρₘ
  obtain ⟨T, j, _, _, hT, hεT, hj, _, htrans⟩ :=
    planeDiscrete_fixedVk_transition m k hk
  obtain ⟨U, _a, hU, hUzero, _hUden, _hmero, hKS⟩ :=
    hPlaneIntegral m k hk
  refine ⟨U, T, j, hU, ⟨0, hUzero⟩, hT, hj, hεT, ?_⟩
  intro x t hu hden
  obtain ⟨A, hA, hAT, _hAj⟩ := hKS x t hu T hT j hj
  exact ⟨A, hAT, htrans x t A hA hAT hden⟩

/-- The scalar of the source-normalized Knapp--Stein operator on the
constructed $V_{k+1}$ is the meromorphic continuation of
`(u-(k+1)/2)/(u+(k+1)/2)`, with `u=x-t`.  Equality is stated at the level of
meromorphic germs, so that it does not assign arbitrary values at poles. -/
theorem planeKnappStein_Vk_meromorphic_scalar
    (hPlaneIntegral : NormalizedPlaneIntertwinerStatement)
    (m k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℂ → ℂ, MeromorphicOn a Set.univ ∧
      ∀ z : ℂ,
        (fun w : ℂ ↦ (w + ((k : ℂ) + 1) / 2) * a w) =ᶠ[𝓝[≠] z]
          (fun w : ℂ ↦ w - ((k : ℂ) + 1) / 2) := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  let ρ := planeDiscreteCompactAction k (by omega : 0 < k)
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
  let πₘ := planeOriginalSpecialOrthogonalInduction ρₘ
  obtain ⟨T, j, _, _, hT, _, hj, _, htrans⟩ :=
    planeDiscrete_fixedVk_transition m k hk
  obtain ⟨U, a, hU, hUzero, hUden, hmero, hKS⟩ :=
    hPlaneIntegral m k hk
  refine ⟨a, hmero, ?_⟩
  have hj' : j.toLinearMap ≠ 0 := by
    intro hz
    apply hj
    apply Representation.IntertwiningMap.toLinearMap_injective
    simpa using hz
  obtain ⟨v, hv⟩ : ∃ v, j.toLinearMap v ≠ 0 := by
    by_contra hnone
    have hzero : ∀ v, j.toLinearMap v = 0 := by
      intro v
      by_contra hv
      exact hnone ⟨v, hv⟩
    exact hj' (LinearMap.ext hzero)
  have heq (u : ℂ) (hu : u ∈ U) :
      (u + ((k : ℂ) + 1) / 2) * a u = u - ((k : ℂ) + 1) / 2 := by
    have hu' : u - (0 : ℂ) ∈ U := by simpa using hu
    obtain ⟨A, hA, hAT, hAj⟩ := hKS u 0 hu' T hT j hj
    have hden : u - (0 : ℂ) + ((k : ℂ) + 1) / 2 ≠ 0 := hUden _ hu'
    have htr := htrans u 0 A hA hAT hden
    have hscalar : a u =
        (u - ((k : ℂ) + 1) / 2) / (u + ((k : ℂ) + 1) / 2) := by
      have he : a u • j.toLinearMap =
          ((u - ((k : ℂ) + 1) / 2) / (u + ((k : ℂ) + 1) / 2)) •
            j.toLinearMap := by
        simpa only [sub_zero] using hAj.symm.trans htr
      have hev := LinearMap.congr_fun he v
      change a u • j.toLinearMap v =
        ((u - ((k : ℂ) + 1) / 2) / (u + ((k : ℂ) + 1) / 2)) • j.toLinearMap v at hev
      exact (smul_left_inj (R := ℂ) (m := j.toLinearMap v) hv).mp hev
    rw [hscalar]
    calc
      (u + ((k : ℂ) + 1) / 2) *
          ((u - ((k : ℂ) + 1) / 2) / (u + ((k : ℂ) + 1) / 2)) =
        ((u - ((k : ℂ) + 1) / 2) / (u + ((k : ℂ) + 1) / 2)) *
          (u + ((k : ℂ) + 1) / 2) := mul_comm _ _
      _ = u - ((k : ℂ) + 1) / 2 :=
        div_mul_cancel₀ _ (by simpa only [sub_zero] using hden)
  have hf : MeromorphicOn
      (fun w : ℂ ↦ (w + ((k : ℂ) + 1) / 2) * a w) Set.univ :=
    (MeromorphicOn.id.add (MeromorphicOn.const _)).mul hmero
  have hg : MeromorphicOn
      (fun w : ℂ ↦ w - ((k : ℂ) + 1) / 2) Set.univ :=
    MeromorphicOn.id.sub (MeromorphicOn.const _)
  exact meromorphic_eventuallyEq_of_open_agreement hf hg hU ⟨0, hUzero⟩ heq

end ClassicalFPP.SectionFour.RealPlane

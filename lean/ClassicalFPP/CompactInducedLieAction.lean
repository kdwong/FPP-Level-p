import ClassicalFPP.CompactInductionMaps
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactInductionNaturality

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct

namespace ClassicalFPP.CompactSections

private local instance actionReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X

private local instance actionTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

variable {C K E H A B V : Type*} [Group C] [Group K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IK : ModelWithCorners ℝ E H} [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup V] [Module ℂ V]

private local instance partGroup (ρ : Representation ℂ K V) :
    AddCommGroup (smoothLocallyFinitePart IK ρ).toSubmodule := Submodule.addCommGroup (R := ℂ) _

/-- Compact covariance, compact differentiation and the inducing evaluation identity. -/
def IsCompactInducedLieAction (i : C →* K) (ρ : Representation ℂ C V)
    (α : Representation ℂ K (ℂ ⊗[ℝ] A))
    (a : B →ₗ[ℝ] A) (b : GroupLieAlgebra IK K →ₗ[ℝ] A)
    (δ : (ℂ ⊗[ℝ] B) →ₗ[ℂ] Module.End ℂ V)
    (Γ : (ℂ ⊗[ℝ] A) →ₗ[ℂ]
      Module.End ℂ (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule) : Prop :=
  let S := smoothLocallyFinitePart IK (coind i ρ)
  (∀ k X v, S.toRepresentation k (Γ X v) = Γ (α k X) (S.toRepresentation k v)) ∧
  (∀ Z, Γ (1 ⊗ₜ[ℝ] b Z) = smoothLocallyFiniteDifferential
    (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i ρ)) Z) ∧
  (∀ Y v, (Γ (1 ⊗ₜ[ℝ] a Y) v).val.val 1 = δ (1 ⊗ₜ[ℝ] Y) (v.val.val 1))

/-- The defining identities determine the entire ambient action when the tangent images span. -/
theorem compactInducedLieAction_unique (i : C →* K) (ρ : Representation ℂ C V)
    (α : Representation ℂ K (ℂ ⊗[ℝ] A))
    (a : B →ₗ[ℝ] A) (b : GroupLieAlgebra IK K →ₗ[ℝ] A)
    (δ : (ℂ ⊗[ℝ] B) →ₗ[ℂ] Module.End ℂ V)
    (Γ Γ' : (ℂ ⊗[ℝ] A) →ₗ[ℂ]
      Module.End ℂ (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule)
    (hs : Function.Surjective (a.coprod b))
    (hΓ : IsCompactInducedLieAction (IK := IK) i ρ α a b δ Γ)
    (hΓ' : IsCompactInducedLieAction (IK := IK) i ρ α a b δ Γ') : Γ = Γ' := by
  obtain ⟨hC, hK, hP⟩ := hΓ
  obtain ⟨hC', hK', hP'⟩ := hΓ'
  have ht := parabolicCompactInduction_intertwines_of_evaluation (IK := IK)
    i i α a b hs δ δ Γ Γ' hC hC' hK hK' hP hP'
    (Representation.IntertwiningMap.id _) (LinearMap.id) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  apply LinearMap.ext
  intro X
  apply LinearMap.ext
  intro v
  exact ht X v

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]

/-- The normalized compact action at the identity is the inducing action
minus the compact differential. The parabolic and compact tangent components
are those in the decomposition of Lemma 3.6. -/
theorem compactInducedLieAction_evaluation
    (i : C →* K) (ρ : Representation ℂ C V) (τ : Representation ℂ K U)
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ)
    (α : Representation ℂ K (ℂ ⊗[ℝ] A))
    (a : B →ₗ[ℝ] A) (b : GroupLieAlgebra IK K →ₗ[ℝ] A)
    (δ : (ℂ ⊗[ℝ] B) →ₗ[ℂ] Module.End ℂ V)
    (Γ : (ℂ ⊗[ℝ] A) →ₗ[ℂ]
      Module.End ℂ (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule)
    (hΓ : IsCompactInducedLieAction (IK := IK) i ρ α a b δ Γ)
    (T : τ.IntertwiningMap (smoothLocallyFinitePart IK (coind i ρ)).toRepresentation)
    (Y : B) (Z : GroupLieAlgebra IK K) (u : U) :
    (Γ (1 ⊗ₜ[ℝ] (a Y - b Z)) (T u)).val.val 1 =
      δ (1 ⊗ₜ[ℝ] Y) ((T u).val.val 1) -
        (T (finiteRepresentationDifferential inferInstance τ hτ Z u)).val.val 1 := by
  rw [TensorProduct.tmul_sub, map_sub, LinearMap.sub_apply]
  change (Γ (1 ⊗ₜ[ℝ] a Y) (T u)).val.val 1 - (Γ (1 ⊗ₜ[ℝ] b Z) (T u)).val.val 1 = _
  rw [hΓ.2.2, hΓ.2.1]
  congr 1
  exact congrArg (fun v : (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule ↦ v.val.val 1)
    (smoothLocallyFiniteDifferential_natural_of_finite inferInstance hτ
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i ρ)) T Z u).symm

/-- Compact covariance recovers the section from the inducing evaluation
on the tensor product of the tangent representation and the compact type. -/
theorem compactInducedLieAction_section_formula
    (i : C →* K) (ρ : Representation ℂ C V) (τ : Representation ℂ K U)
    (α : Representation ℂ K (ℂ ⊗[ℝ] A))
    (a : B →ₗ[ℝ] A) (b : GroupLieAlgebra IK K →ₗ[ℝ] A)
    (δ : (ℂ ⊗[ℝ] B) →ₗ[ℂ] Module.End ℂ V)
    (Γ : (ℂ ⊗[ℝ] A) →ₗ[ℂ]
      Module.End ℂ (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule)
    (hΓ : IsCompactInducedLieAction (IK := IK) i ρ α a b δ Γ)
    (T : τ.IntertwiningMap (smoothLocallyFinitePart IK (coind i ρ)).toRepresentation)
    (X : ℂ ⊗[ℝ] A) (u : U) (k : K) :
    (Γ X (T u)).val.val k = (Γ (α k X) (T (τ k u))).val.val 1 := by
  have he := hΓ.1 k X (T u)
  rw [← T.isIntertwining] at he
  have h := congrArg (fun v : (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule ↦ v.val.val 1) he
  change (Γ X (T u)).val.val (1 * k) = (Γ (α k X) (T (τ k u))).val.val 1 at h
  simpa only [one_mul] using h

end ClassicalFPP.CompactSections

import ClassicalFPP.LorentzRootSpace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct

namespace ClassicalFPP.NormalizedParabolic

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- The half-sum of restricted roots includes their root-space multiplicities. -/
def halfRootSum {ι : Type*} [Fintype ι] (α : ι → A →ₗ[ℝ] ℝ) (m : ι → ℕ) : A →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ i, (m i : ℝ) • α i

theorem halfRootSum_apply {ι : Type*} [Fintype ι] (α : ι → A →ₗ[ℝ] ℝ) (m : ι → ℕ) (a : A) :
    halfRootSum α m a = (∑ i, (m i : ℝ) * α i a) / 2 := by
  simp only [halfRootSum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  ring

def complexHalfRootSum {ι : Type*} [Fintype ι] (α : ι → A →ₗ[ℝ] ℝ) (m : ι → ℕ) : A →ₗ[ℝ] ℂ :=
  (Algebra.linearMap ℝ ℂ).comp (halfRootSum α m)

theorem rankOne_halfRootSum {I : Type*} [Fintype I] [DecidableEq I] (i₀ : I) :
    halfRootSum (fun _ : Unit ↦ (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (fun _ ↦ Fintype.card I - 1) 1 =
      LorentzRankOne.positiveHalfSum i₀ := by
  rw [halfRootSum_apply, LorentzRankOne.positiveHalfSum_eq]
  simp

section Inducing

variable {B M Y : Type*} [Group B] [Group M] [AddCommGroup Y] [Module ℂ Y]
  (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M Y)
  (ρ ν : A →ₗ[ℝ] ℂ)

/-- Normalized induction with an explicit modular half-sum on the full split parameter space. -/
def inducing : Representation ℂ B Y := normalizedInducingRepresentation m logA δ ∅ (ν + ρ)

theorem inducing_apply (b : B) :
    inducing m logA δ ρ ν b = Complex.exp ((ν + ρ) (logA b).toAdd) • δ (m b) := by
  simp [inducing, normalizedInducingRepresentation]

theorem inducing_comp {S : Type*} [Group S] (j : S →* B) (hlog : logA.comp j = 1) :
    (inducing m logA δ ρ ν).comp j = δ.comp (m.comp j) :=
  normalizedInducingRepresentation_comp m logA δ ∅ (ν + ρ) j hlog

/-- The existing normalization is recovered when all supplied roots have multiplicity one. -/
theorem inducing_eq_original (roots : Finset (A →ₗ[ℝ] ℝ))
    (hρ : ρ = (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)) :
    inducing m logA δ ρ ν = normalizedInducingRepresentation m logA δ roots ν := by
  ext b v
  simp [inducing, normalizedInducingRepresentation, hρ]

end Inducing

section Smooth

variable {E H G M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (IG : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup IG ∞ G] [Group M]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [Module.Finite ℂ Y]
  (B K : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
  (δ : Representation ℂ M Y) (ρ ν : A →ₗ[ℝ] ℂ)

/-- The actual smooth compact-finite induced module with the multiplicity-weighted shift. -/
abbrev principalSeries := normalizedPrincipalSeries IG B K m logA δ ∅ (ν + ρ)

/-- Every finite compact type has finite multiplicity when the ambient group is $BK$. -/
theorem finite_multiplicities {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (hBK : ∀ g : G, ∃ (b : B) (k : K), (b : G) * (k : G) = g) (τ : Representation ℂ K U) :
    Module.Finite ℂ (τ.IntertwiningMap (principalSeries IG B K m logA δ ρ ν).toRepresentation) :=
  finite_intertwiningMap_normalizedPrincipalSeries IG B K m logA δ ∅ (ν + ρ) hBK τ

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The ambient complex Lie action is the existing differentiated right-translation action. -/
abbrev lieAction := normalizedPrincipalSeriesLieAction IG B K m logA δ ∅ (ν + ρ)

end Smooth
end ClassicalFPP.NormalizedParabolic

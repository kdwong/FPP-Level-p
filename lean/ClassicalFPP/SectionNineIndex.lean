import ClassicalFPP.SectionNineImage

/-! The negative index on a compact multiplicity space. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {m : ℕ} {τ : Representation ℂ K (Fin m → ℂ)}
  (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)

/-- The diagonal value of the form on a multiplicity space, computed by
taking the trace in the chosen coordinates of the compact representation. -/
def traceValue (f : τ.IntertwiningMap ρ) : ℝ :=
  ∑ i : Fin m, (H (f (Pi.single i 1)) (f (Pi.single i 1))).re

/-- Existence of a negative definite space of dimension at least $r$.
Strict negativity away from zero forces the linear map to be injective. -/
def NegativeIndexAtLeast (ρ : Representation ℂ K V) {m : ℕ}
    (τ : Representation ℂ K (Fin m → ℂ)) (r : ℕ) : Prop :=
  ∃ f : (Fin r → ℂ) →ₗ[ℂ] τ.IntertwiningMap ρ, ∀ x, x ≠ 0 → traceValue H (f x) < 0

theorem traceValue_smul (f : τ.IntertwiningMap ρ) (c : ℂ) :
    traceValue H (c • f) = Complex.normSq c * traceValue H f := by
  rw [traceValue,traceValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let y := f (Pi.single i 1)
  change (H (c • y) (c • y)).re = Complex.normSq c * (H y y).re
  rw [map_smulₛₗ H c y,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,mul_comm (conj c),Complex.mul_conj]
  simp

theorem negative_index_one :
    NegativeIndexAtLeast H ρ τ 1 ↔ ∃ f : τ.IntertwiningMap ρ, traceValue H f < 0 := by
  constructor
  · rintro ⟨F,hF⟩
    exact ⟨_,hF 1 one_ne_zero⟩
  rintro ⟨f,hf⟩
  let F : (Fin 1 → ℂ) →ₗ[ℂ] τ.IntertwiningMap ρ := (LinearMap.proj 0).smulRight f
  refine ⟨F,fun x hx ↦ ?_⟩
  have h : x 0 ≠ 0 := fun hzero ↦ hx (funext fun j ↦ (congrArg x (Subsingleton.elim j 0)).trans hzero)
  change traceValue H (x 0 • f) < 0
  rw [traceValue_smul]
  exact mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr h) hf

theorem negative_vector_of_index (h : NegativeIndexAtLeast H ρ τ 1) :
    ∃ v ∈ isotypic τ ρ, (H v v).re < 0 := by
  obtain ⟨f,hf⟩ := (negative_index_one H).mp h
  by_contra! hn
  apply hf.not_ge
  exact Finset.sum_nonneg fun i _ ↦ hn _ ⟨f ⊗ₜ[ℂ] Pi.single i 1,rfl⟩

end ClassicalFPP.SectionNine

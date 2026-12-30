import SharedGK.Modules.Basic
import Mathlib.RepresentationTheory.Irreducible
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneScalarContinuation

noncomputable section

open Representation Langlands.RealCoveringGroups Set
open scoped Topology

namespace ClassicalFPP

section Algebraic

variable {E F V W : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The projected intertwining identity determines the normalized operator
on the entire detecting type, as in Lemma 3.7. -/
theorem compact_transition_of_intertwining
    (A : V →ₗ[ℂ] W) (i : F →ₗ[ℂ] V) (j : F →ₗ[ℂ] W)
    (φ : E →ₗ[ℂ] F) (hφ : Function.Surjective φ) (u κ : ℂ) (hd : u + κ ≠ 0)
    (h : A.comp ((u + κ) • i.comp φ) = (u - κ) • j.comp φ) :
    A.comp i = ((u - κ) / (u + κ)) • j := by
  ext v
  obtain ⟨x, rfl⟩ := hφ v
  have he := LinearMap.congr_fun h x
  change A ((u + κ) • i (φ x)) = (u - κ) • j (φ x) at he
  rw [map_smul] at he
  have := congrArg (fun w : W ↦ (u + κ)⁻¹ • w) he
  simpa only [smul_smul, inv_mul_cancel₀ hd, one_smul, div_eq_mul_inv, mul_comm,
    LinearMap.comp_apply, LinearMap.smul_apply] using this

/-- A nonzero map onto an irreducible compact type supplies the surjectivity
needed in the transition calculation. -/
theorem compact_transition_of_irreducible
    {K : Type*} [Monoid K] (δ : Representation ℂ K E) (τ : Representation ℂ K F)
    [IsIrreducible τ] (φ : δ.IntertwiningMap τ) (hφ : φ ≠ 0)
    (A : V →ₗ[ℂ] W) (i : F →ₗ[ℂ] V) (j : F →ₗ[ℂ] W)
    (u κ : ℂ) (hd : u + κ ≠ 0)
    (h : A.comp ((u + κ) • i.comp φ.toLinearMap) = (u - κ) • j.comp φ.toLinearMap) :
    A.comp i = ((u - κ) / (u + κ)) • j :=
  compact_transition_of_intertwining A i j φ.toLinearMap
    ((IsIrreducible.surjective_or_eq_zero φ).resolve_right hφ) u κ hd h

/-- The same projected identity proves injectivity on the detecting type
at each parameter away from the numerator and denominator walls. -/
theorem compact_transition_injective
    (A : V →ₗ[ℂ] W) (i : F →ₗ[ℂ] V) (j : F →ₗ[ℂ] W)
    (φ : E →ₗ[ℂ] F) (hφ : Function.Surjective φ) (hj : Function.Injective j)
    (u κ : ℂ) (hd : u + κ ≠ 0) (hn : u ≠ κ)
    (h : A.comp ((u + κ) • i.comp φ) = (u - κ) • j.comp φ) :
    Function.Injective (A.comp i) := by
  rw [compact_transition_of_intertwining A i j φ hφ u κ hd h]
  intro x y hxy
  apply hj
  exact smul_right_injective W (div_ne_zero (sub_ne_zero.mpr hn) hd) hxy

end Algebraic

variable {E F V W : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The transition identity on positive real parameters determines the
meromorphic operator and its ordinary values wherever the denominator is nonzero. -/
theorem compact_transition_meromorphic
    (A : ℂ → V →ₗ[ℂ] W) (i : F →ₗ[ℂ] V) (j : F →ₗ[ℂ] W)
    (φ : E →ₗ[ℂ] F) (hφ : Function.Surjective φ) (κ : ℝ)
    (hmer : ∀ v, MeromorphicOn (fun z ↦ A z (i v)) univ)
    (hstep : ∀ s : ℝ, 0 < s → (A s).comp (((s + κ : ℝ) : ℂ) • i.comp φ) =
      ((s - κ : ℝ) : ℂ) • j.comp φ) :
    ∀ v, (∀ z : ℂ, (fun w ↦ A w (i v)) =ᶠ[𝓝[≠] z]
      (fun w ↦ ((w - κ) / (w + κ)) • j v)) ∧
      ∀ z : ℂ, ContinuousAt (fun w ↦ A w (i v)) z → z + κ ≠ 0 →
        A z (i v) = ((z - κ) / (z + κ)) • j v := by
  intro v
  have he (s : ℝ) (hs : 0 < s) : ((s : ℂ) + κ) • A s (i v) = ((s : ℂ) - κ) • j v := by
    obtain ⟨x, rfl⟩ := hφ v
    have h := LinearMap.congr_fun (hstep s hs) x
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
      Complex.ofReal_add, Complex.ofReal_sub] using h
  have heq := meromorphic_eventuallyEq_of_positive_real
    ((MeromorphicOn.id.add (MeromorphicOn.const (κ : ℂ))).smul (hmer v))
    ((MeromorphicOn.id.sub (MeromorphicOn.const (κ : ℂ))).smul (MeromorphicOn.const (j v))) he
  have hf (z : ℂ) : (fun w ↦ A w (i v)) =ᶠ[𝓝[≠] z]
      (fun w ↦ ((w - κ) / (w + κ)) • j v) := by
    have hd : ∀ᶠ w in 𝓝[≠] z, w ≠ -(κ : ℂ) := by
      by_cases hz : z = -(κ : ℂ)
      · subst z
        exact self_mem_nhdsWithin
      · exact eventually_ne_nhdsWithin hz
    filter_upwards [heq z, hd] with w hw hd
    change (w + κ) • A w (i v) = (w - κ) • j v at hw
    have := congrArg (fun x : W ↦ (w + κ)⁻¹ • x) hw
    have hden : w + (κ : ℂ) ≠ 0 := fun h ↦ hd (eq_neg_of_add_eq_zero_left h)
    rw [smul_smul, inv_mul_cancel₀ hden, one_smul, smul_smul] at this
    simpa only [div_eq_mul_inv, mul_comm] using this
  refine ⟨hf, fun z hz hd ↦ ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (hz.tendsto.mono_left nhdsWithin_le_nhds)
    ((((continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) hd).smul
      continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds) (hf z)

end ClassicalFPP

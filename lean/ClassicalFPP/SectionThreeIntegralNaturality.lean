import ClassicalFPP.SectionThreeSelection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open MeasureTheory

namespace ClassicalFPP.SectionThree

/-- A continuous map of inducing fibers commutes with a convergent
intertwining integral. -/
theorem convergent_intertwining_integral_natural
    {Ω Z W : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (μ : Measure Ω) (j : Z →L[ℂ] W) (f : Ω → Z) (hf : Integrable f μ) :
    (∫ n, j (f n) ∂μ) = j (∫ n, f n ∂μ) :=
  j.integral_comp_comm hf

/-- A parameter displacement vanishing on the derived Levi leaves the
compact intertwining integral unchanged when its split components lie in
that derived Levi. The parameter includes the fixed normalizing shift. -/
theorem central_twist_intertwining_integral_constant
    {Ω K L H E : Type*} [MeasurableSpace Ω]
    [AddCommGroup L] [Module ℂ L] [AddCommGroup H] [Module ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure Ω) (derived : H →ₗ[ℂ] L) (ν z : L →ₗ[ℂ] ℂ)
    (hz : z.comp derived = 0)
    (a : Ω → K → L) (k : Ω → K → K)
    (ha : ∀ n g, a n g ∈ derived.range) (f : K → E) (v : ℂ) (g : K) :
    (∫ n, Complex.exp ((ν + v • z) (a n g)) • f (k n g) ∂μ) =
      ∫ n, Complex.exp (ν (a n g)) • f (k n g) ∂μ := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨y, hy⟩ := ha n g
  have hzy : z (a n g) = 0 := by
    rw [← hy]
    exact LinearMap.congr_fun hz y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hzy, smul_zero, add_zero]

/-- Naturality of meromorphic parabolic operators follows from their
convergent integral expressions and extends to every regular parameter. -/
theorem meromorphic_naturality_of_convergent_integrals
    {Ω U V Z W : Type*} [MeasurableSpace Ω]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (μ : Measure Ω) (i : U →ₗ[ℂ] V) (j : Z →L[ℂ] W)
    (A : ℂ → V →ₗ[ℂ] W) (B : ℂ → U →ₗ[ℂ] Z)
    (kernel : ℝ → U → Ω → Z)
    (hkernel : ∀ s, 0 < s → ∀ u, Integrable (kernel s u) μ)
    (hAI : ∀ (s : ℝ), 0 < s → ∀ u, A s (i u) = ∫ n, j (kernel s u n) ∂μ)
    (hBI : ∀ (s : ℝ), 0 < s → ∀ u, B s u = ∫ n, kernel s u n ∂μ)
    (hA : ∀ u, MeromorphicOn (fun z ↦ A z (i u)) Set.univ)
    (hB : ∀ u, MeromorphicOn (fun z ↦ j (B z u)) Set.univ)
    (z : ℂ) (u : U)
    (hrA : ContinuousAt (fun w ↦ A w (i u)) z)
    (hrB : ContinuousAt (fun w ↦ j (B w u)) z) :
    A z (i u) = j (B z u) := by
  apply meromorphic_naturality_at_regular i j.toLinearMap A B hA hB
    (z := z) (u := u) (hrA := hrA) (hrB := hrB)
  intro s hs u
  rw [hAI s hs u, hBI s hs u]
  exact convergent_intertwining_integral_natural μ j (kernel s u) (hkernel s hs u)

end ClassicalFPP.SectionThree

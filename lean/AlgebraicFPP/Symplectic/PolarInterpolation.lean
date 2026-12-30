import SharedGK.Modules.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Interpolation of a point along the positive eigenspaces of a translation. -/

noncomputable section
open Module Filter Topology
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.CompactMultiplicity

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The positive real eigenspaces span the whole space. In particular,
every vector is a sum of finitely many positive eigenvectors. -/
def PositiveSpectrum (T : End ℂ V) : Prop :=
  (⨆ t : ℝ, T.eigenspace (Complex.exp (t : ℂ))) = ⊤

namespace PositiveSpectrum

variable {T : End ℂ V} (h : PositiveSpectrum T)

include h in
theorem induction {motive : V → Prop} (x : V)
    (eig : ∀ (t : ℝ) (u : V), T u = Complex.exp (t : ℂ) • u → motive u)
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u + v)) :
    motive x := by
  have hx : x ∈ ⨆ t : ℝ, T.eigenspace (Complex.exp (t : ℂ)) := by
    rw [h]
    exact Submodule.mem_top
  exact Submodule.iSup_induction (motive := motive) _ hx
    (fun t u hu ↦ eig t u (End.mem_eigenspace_iff.mp hu)) zero add

include h in
private theorem internal :
    DirectSum.IsInternal (fun t : ℝ ↦ T.eigenspace (Complex.exp (t : ℂ))) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ h
  have hi : Function.Injective (fun t : ℝ ↦ Complex.exp (t : ℂ)) := by
    intro t u htu
    dsimp only at htu
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at htu
    exact Real.exp_injective (Complex.ofReal_injective htu)
  exact T.eigenspaces_iSupIndep.comp hi

/-- The value of the character of a positive eigenvalue along the
complex line whose real axis gives the compact real form. -/
def weight (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((z * Complex.I - 1) * (t : ℂ) / 2)

theorem weight_add (z : ℂ) (s t : ℝ) :
    weight z (s + t) = weight z s * weight z t := by
  unfold weight
  rw [Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

theorem weight_real (x t : ℝ) :
    conj (weight (x : ℂ) (-t)) = weight (x : ℂ) t * Complex.exp (t : ℂ) := by
  unfold weight
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_div₀, map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, map_neg, map_ofNat]
  ring

theorem weight_neg_I (t : ℝ) : weight (-Complex.I) t = 1 := by
  simp [weight, Complex.I_mul_I]

/-- On the eigenspace of eigenvalue $e^t$, multiply a given linear
functional by $\exp((iz-1)t/2)$. -/
def interpolate (h : PositiveSpectrum T) (p : V →ₗ[ℂ] ℂ) (z : ℂ) : V →ₗ[ℂ] ℂ :=
  let E (t : ℝ) := T.eigenspace (Complex.exp (t : ℂ))
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) h.internal
  (DirectSum.toModule ℂ ℝ ℂ fun t ↦ weight z t • (p.comp (E t).subtype)).comp e.symm.toLinearMap

include h in
theorem interpolate_eigen (p : V →ₗ[ℂ] ℂ) (z : ℂ) (t : ℝ) (u : V)
    (hu : T u = Complex.exp (t : ℂ) • u) :
    h.interpolate p z u = weight z t * p u := by
  let E (s : ℝ) := T.eigenspace (Complex.exp (s : ℂ))
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) h.internal
  let y : E t := ⟨u, End.mem_eigenspace_iff.mpr hu⟩
  have he : e (DirectSum.lof ℂ ℝ (fun s ↦ ↥(E s)) t y) = u := DirectSum.coeLinearMap_lof E t y
  change DirectSum.toModule ℂ ℝ ℂ (fun s ↦ weight z s • (p.comp (E s).subtype)) (e.symm u) = _
  rw [e.symm_apply_eq.mpr he.symm, DirectSum.toModule_lof]
  rfl

include h in
theorem analytic (p : V →ₗ[ℂ] ℂ) (u : V) :
    AnalyticOnNhd ℂ (fun z ↦ h.interpolate p z u) Set.univ := by
  induction u using h.induction with
  | zero => simpa only [map_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ ↦ (0 : ℂ)) Set.univ)
  | add u v hu hv => simpa only [map_add, Pi.add_def] using hu.add hv
  | eig t x hx =>
    simp_rw [h.interpolate_eigen p _ t x hx]
    unfold weight
    apply AnalyticOnNhd.mul _ analyticOnNhd_const
    apply AnalyticOnNhd.cexp
    apply AnalyticOnNhd.div_const
    apply AnalyticOnNhd.mul _ analyticOnNhd_const
    have hz : AnalyticOnNhd ℂ (fun z : ℂ ↦ z * Complex.I) Set.univ :=
      analyticOnNhd_id.mul analyticOnNhd_const
    simpa only [Pi.sub_def] using hz.sub
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ ↦ (1 : ℂ)) Set.univ)

include h in
theorem interpolate_neg_I (p : V →ₗ[ℂ] ℂ) (u : V) :
    h.interpolate p (-Complex.I) u = p u := by
  induction u using h.induction with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | eig t u hu => rw [h.interpolate_eigen p _ t u hu, weight_neg_I, one_mul]

end PositiveSpectrum

/-- Two entire functions agreeing on the real axis agree everywhere. -/
theorem entire_eq_of_real {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (h : ∀ x : ℝ, f x = g x) : f = g := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ _ ↦ by simp_all)
  exact hf.eq_of_frequently_eq hg (ht.frequently (Eventually.frequently (Eventually.of_forall h)))

end ClassicalFPP.CompactMultiplicity

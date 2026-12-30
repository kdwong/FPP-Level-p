import AlgebraicFPP.CompactMultiplicityScalar
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate MonoidAlgebra Classical
set_option autoImplicit false
set_option maxHeartbeats 380000
namespace ClassicalFPP.SectionNine

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {τ : Representation ℂ K W} [IsIrreducible τ] {ρ : Representation ℂ K V}
    (p : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hp : p.IsSymm)
    (hpos : ∀ w, w ≠ 0 → 0 < (p w w).re)
    (hi : ∀ k x y, p (τ k x) (τ k y) = p x y)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hH : ∀ k x y, H (ρ k x) (ρ k y) = H x y)
include hp hpos hi hH

/-- If the form has a negative vector in a compact isotypic summand,
one copy of that type contains a negative vector. -/
theorem negative_in_one_copy {x : V} (hx : x ∈ isotypic τ ρ) (hn : (H x x).re < 0) :
    ∃ f : τ.IntertwiningMap ρ, ∃ w : W, (H (f w) (f w)).re < 0 := by
  let : InnerProductSpace.Core ℂ W := positiveHermitianCore p hp hpos
  let : NormedAddCommGroup W := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore inferInstance
  let b := stdOrthonormalBasis ℂ W
  have hb (i j) : p (b i) (b j) = if i = j then 1 else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal) i j
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨m, hm⟩ := TensorProduct.eq_repr_basis_right b.toBasis t
  have ht : ∑ i, m i ⊗ₜ[ℂ] b i = t := by
    rw [m.sum_fintype _ (by intro i; simp only [TensorProduct.zero_tmul])] at hm
    exact hm
  have ho (i j) (h : i ≠ j) : H (m i (b i)) (m j (b j)) = 0 := by
    obtain ⟨c,hc⟩ := multiplicity_scalar p hp hpos hi H hH (m i) (m j)
    rw [hc, hb, if_neg h, mul_zero]
  rw [← ht, map_sum] at hn
  change (H (∑ i, m i (b i)) (∑ i, m i (b i))).re < 0 at hn
  simp only [map_sum, LinearMap.sum_apply, Complex.re_sum] at hn
  by_contra! hall
  apply hn.not_ge
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · exact hall (m i) (b i)
  · intro j _ hji
    rw [ho j i hji, Complex.zero_re]
  · simp

end ClassicalFPP.SectionNine

import AlgebraicFPP.CompactNegativeMap

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate MonoidAlgebra Classical
set_option autoImplicit false
set_option maxHeartbeats 380000
namespace ClassicalFPP.SectionNine

variable {K V : Type*} {m : ℕ} [Group K] [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ K (Fin m → ℂ)} [IsIrreducible τ] {ρ : Representation ℂ K V}
    (p : (Fin m → ℂ) →ₗ⋆[ℂ] (Fin m → ℂ) →ₗ[ℂ] ℂ) (hp : p.IsSymm)
    (hpos : ∀ w, w ≠ 0 → 0 < (p w w).re)
    (hi : ∀ k x y, p (τ k x) (τ k y) = p x y)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hH : ∀ k x y, H (ρ k x) (ρ k y) = H x y)
include hp hpos hi hH

/-- A negative vector on the isotypic component gives a negative
direction on the space of compact intertwiners. The coordinate basis
used to compute the trace need not be orthonormal. -/
theorem negative_index_of_vector {x : V} (hx : x ∈ isotypic τ ρ) (hn : (H x x).re < 0) :
    NegativeIndexAtLeast H ρ τ 1 := by
  obtain ⟨f,w,hw⟩ := negative_in_one_copy p hp hpos hi H hH hx hn
  obtain ⟨c,hc⟩ := multiplicity_scalar p hp hpos hi H hH f f
  have hd (v) : (H (f v) (f v)).re = c.re * (p v v).re := by
    have hh : conj (p v v) = p v v := hp.eq v v
    obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hh
    rw [hc,hr,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hw' : w ≠ 0 := by
    intro h
    simp [h] at hw
  rw [hd] at hw
  have hc' : c.re < 0 := neg_of_mul_neg_left hw (hpos w hw').le
  obtain ⟨i,_⟩ := Function.ne_iff.mp hw'
  refine (negative_index_one H).mpr ⟨f, Finset.sum_neg ?_ ⟨i,Finset.mem_univ i⟩⟩
  intro j _
  rw [hd]
  refine mul_neg_of_neg_of_pos hc' (hpos _ ?_)
  intro h
  have he := congrFun h j
  simp at he

/-- The multiplicity index detects negativity on the entire isotypic component. -/
theorem negative_index_iff_vector :
    NegativeIndexAtLeast H ρ τ 1 ↔ ∃ x ∈ isotypic τ ρ, (H x x).re < 0 :=
  ⟨negative_vector_of_index H, fun ⟨_,hx,hn⟩ ↦ negative_index_of_vector p hp hpos hi H hH hx hn⟩

end ClassicalFPP.SectionNine

import ClassicalFPP.SectionSevenCompactNeighbor

/-! Occurrence in an isotropy tensor product for a weight of maximal
Euclidean length. The proof applies the compact highest-vector criterion
to each positive root in the direction of the putative raised weight. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace CompactWeightData
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (D : CompactWeightData P)
  {ι : Type} [Fintype ι]


/-- Raising by one more than the length of the first string increases
the squared norm whenever the displaced highest weight is dominant. -/
theorem raised_norm (v a : ι → ℝ) (m : ℕ)
    (ha : 0 < a ⬝ᵥ a)
    (h : 0 ≤ (m : ℝ) * (a ⬝ᵥ a) + 2 * (v ⬝ᵥ a)) :
    v ⬝ᵥ v < (v + ((m : ℝ) + 1) • a) ⬝ᵥ (v + ((m : ℝ) + 1) • a) := by
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have ht := mul_pos hm (add_pos_of_nonneg_of_pos h ha)
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul,dotProduct_comm a v]
  linarith

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

/-- A weight of maximal norm gives a neighboring compact type if the
sum is dominant. The bound is the inequality twice the scalar product
is at most the sum of the two squared norms. -/
theorem maximalWeight_neighbor
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (μ : CompactType A₀) {χ ν : Module.Dual ℂ D.h} (hμ : D.IsHighestWeight μ χ)
    (weight : ∃ u : ℂ ⊗[ℝ] g₀, u ∈ P.p ∧ u ≠ 0 ∧
      ∀ Y : D.h, ⁅((Y : P.k) : ℂ ⊗[ℝ] g₀),u⁆ = ν Y • u)
    (H : (ι → ℝ) → D.h) (v : ι → ℝ) (eval : ∀ x, (ν (H x)).re = v ⬝ᵥ x)
    (roots : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      ∃ a : ι → ℝ, 0 < a ⬝ᵥ a ∧ (∀ x, (α.1 (H x)).re = a ⬝ᵥ x) ∧
      0 ≤ (χ (D.coroot α)).re * (a ⬝ᵥ a) + 2 * (v ⬝ᵥ a))
    (bound : ∀ x (t : ℂ) (w : ℂ ⊗[ℝ] g₀), w ∈ P.p → w ≠ 0 →
      ⁅((H x : P.k) : ℂ ⊗[ℝ] g₀),w⁆ = t • w → 2 * t.re ≤ v ⬝ᵥ v + x ⬝ᵥ x) :
    ∃ τ : CompactType A₀, D.IsHighestWeight τ (χ + ν) ∧ D.IsNeighbor μ τ := by
  apply SectionSeven.compact_neighbor_of_tests D hA hconn μ hμ weight
  intro α ha m hm
  obtain ⟨a,hpos,he,hdom⟩ := roots α ha
  rw [hm, Complex.natCast_re] at hdom
  let x := v + ((m : ℝ) + 1) • a
  have ht : v ⬝ᵥ v < x ⬝ᵥ x := raised_norm v a m hpos hdom
  refine ⟨H x,fun t w hp hn hw ↦ ?_⟩
  have hb := bound x t w hp hn hw
  have hx : x ⬝ᵥ x = v ⬝ᵥ x + ((m : ℝ)+1) * (a ⬝ᵥ x) := by
    exact (add_dotProduct ..).trans (by rw [smul_dotProduct, smul_eq_mul])
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.natCast_re,
    Complex.natCast_im, Complex.one_re, Complex.one_im, add_zero, zero_mul, sub_zero,eval,he]
  linarith

end CompactWeightData
end ClassicalFPP

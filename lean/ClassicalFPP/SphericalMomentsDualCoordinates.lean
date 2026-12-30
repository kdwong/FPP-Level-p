import ClassicalFPP.SphericalMomentsCoordinates

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Matrix
variable {T : Type*} [Fintype T] [DecidableEq T]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ

variable {ι : Type*} [Fintype ι]

/-- The lower coordinates cancel the entire lower block. -/
theorem lower_sum (E F : ι → Mat) (Y : Big)
    (h : ∀ A : Mat, ∑ i, (Matrix.trace (E i*A) / (Fintype.card T : ℂ)) • F i = A) :
    ∑ i, lower (E i) Y • (generator (E i) (F i)).toBlocks₂₁ = Y.toBlocks₂₁ := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (h Y.toBlocks₂₁)
  rw [generator,Matrix.toBlocks_fromBlocks₂₁,smul_neg,smul_smul,← neg_smul]
  congr 1
  unfold lower
  ring

/-- The complementary block is reconstructed by the dual expansion
whenever the two off-diagonal blocks are adjoints for the pairing. -/
theorem transverse_sum [Nonempty T] (E F : ι → Mat) (X : Big)
    (h : ∀ A : Mat, ∑ i, (Matrix.trace (A*F i) / (Fintype.card T : ℂ)) • E i = A)
    (hc : ∀ i, Matrix.trace (X.toBlocks₁₂ * F i) = Matrix.trace (E i * X.toBlocks₂₁)) :
    ∑ i, transverse (E i) X • E i = X.toBlocks₁₂ := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (h X.toBlocks₁₂)
  rw [transverse,hc]

/-- The divergence is the real dimension of one off-diagonal block
times the difference of the normalized diagonal traces. -/
theorem lower_divergence (E F : ι → Mat) (Y : Big)
    (h : ∀ i, E i * F i = 1) (h' : ∀ i, F i * E i = 1) :
    (∑ i, lower (E i) (generator (E i) (F i)*Y-Y*generator (E i) (F i))) =
      (Fintype.card ι : ℂ) * (Matrix.trace Y.toBlocks₁₁ / (Fintype.card T : ℂ) -
        Matrix.trace Y.toBlocks₂₂ / (Fintype.card T : ℂ)) := by
  simp_rw [fun i ↦ lower_bracket (E i) (F i) (h i) (h' i) Y]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sub_div]

end ClassicalFPP.SphericalMoments

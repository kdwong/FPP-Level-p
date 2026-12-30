import ClassicalFPP.SectionEightAreaCoordinates

/-! Evaluation and separation of alternating functionals on coordinate
wedges. -/
noncomputable section
open Matrix
open scoped Classical Matrix ComplexConjugate
namespace ClassicalFPP.SectionEight.Areas
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 2600

variable {r δ : ℕ}
local notation "I" => Index r δ

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pairing_symm (B X : alternating ι) : pairing ι B X = pairing ι X B := by
  change (B.valᵀ * X.val).trace / 2 = (X.valᵀ * B.val).trace / 2
  rw [← trace_transpose (B.valᵀ * X.val),transpose_mul,transpose_transpose]

theorem ext_basic {a b : Module.Dual ℂ (alternating ι)}
    (h : ∀ i j, a (basic i j) = b (basic i j)) : a = b := by
  obtain ⟨X,rfl⟩ := (perfect ι).surjective a
  obtain ⟨Y,rfl⟩ := (perfect ι).surjective b
  have he : X = Y := by
    apply Subtype.ext
    ext i j
    rw [← pairing_basic X,← pairing_basic Y]
    exact h i j
  rw [he]

theorem basic_self (i : ι) : basic i i = 0 := by
  apply Subtype.ext
  exact sub_self _

theorem basic_swap (i j : ι) : basic j i = -basic i j := by
  apply Subtype.ext
  exact (neg_sub _ _).symm

end

theorem areaDual_single (B : alternating I) (i : Fin r) :
    areaDual δ (Pi.single i 1) B = B.val (axis i 0) (axis i 1) := by
  change pairing I (areaEmbedding δ (Pi.single i 1)) B = _
  rw [areaEmbedding_single,pairing_symm,pairing_basic]

theorem areaDual_apply (B : alternating I) (y : Fin r → ℂ) :
    areaDual δ y B = ∑ i, y i * B.val (axis i 0) (axis i 1) := by
  have he : y = ∑ i, y i • (Pi.single i 1 : Fin r → ℂ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,areaDual_single]

end ClassicalFPP.SectionEight.Areas

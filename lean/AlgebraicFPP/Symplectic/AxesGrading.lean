import AlgebraicFPP.Symplectic.AxesCentralizer

/-! Positive complementary diagonal entries determine the same centralizer
exactly when they determine the same partition of the axes. -/

noncomputable section
open Matrix LieAlgebra
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] (s : J ⊕ L ≃ I)
local notation "D[" X "]" => (X ⊕ X)
local notation "M[" X "," R "]" => Matrix (D[X]) (D[X]) R
local notation "U" => D[J] ⊕ D[L]
local notation "sp[" X "]" => LieAlgebra.Symplectic.sp X ℂ

/-- The first summand has grade zero. On the second summand both
gradings are positive and have identical fibres. -/
structure Grading (s : J ⊕ L ≃ I) (w : I → ℝ) (z : L → ℝ) : Prop where
  first : ∀ i, w (s (.inl i)) = 0
  second : ∀ i, 0 < w (s (.inr i))
  positive : ∀ i, 0 < z i
  fibres : ∀ i j, w (s (.inr i)) = w (s (.inr j)) ↔ z i = z j

def signed (v : L → ℝ) : D[L] → ℂ :=
  Sum.elim (fun i ↦ (v i : ℂ)) (fun i ↦ -(v i : ℂ))

theorem signed_nonzero {v : L → ℝ} (hv : ∀ i, 0 < v i) (i : D[L]) :
    signed v i ≠ 0 := by
  cases i with
  | inl j => exact Complex.ofReal_ne_zero.mpr (hv j).ne'
  | inr j => exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hv j).ne')

theorem signed_fibres {v z : L → ℝ} (hv : ∀ i, 0 < v i) (hz : ∀ i, 0 < z i)
    (h : ∀ i j, v i = v j ↔ z i = z j) (i j : D[L]) :
    signed v i = signed v j ↔ signed z i = signed z j := by
  have h₀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (a : ℂ) ≠ -(b : ℂ) := by
    rw [← Complex.ofReal_neg,Ne,Complex.ofReal_inj]
    linarith
  rcases i with i|i <;> rcases j with j|j
  · simpa only [signed,Sum.elim_inl,Complex.ofReal_inj] using h i j
  · exact iff_of_false (h₀ _ _ (hv i) (hv j)) (h₀ _ _ (hz i) (hz j))
  · exact iff_of_false (h₀ _ _ (hv j) (hv i)).symm (h₀ _ _ (hz j) (hz i)).symm
  · simpa only [signed,Sum.elim_inr,neg_inj,Complex.ofReal_inj] using h i j

namespace Grading
variable {s} {w : I → ℝ} {z : L → ℝ} (h : Grading s w z)

include h in
/-- The zero-grade block is arbitrary. The remaining block commutes
with the grading on the complementary symplectic space. -/
theorem centralizer (X : M[I,ℂ]) :
    grade w * X = X * grade w ↔
      ∃ (Y : M[J,ℂ]) (Z : M[L,ℂ]), blocks s ℂ X = fromBlocks Y 0 0 Z ∧
        grade z * Z = Z * grade z := by
  have h₁ : w ∘ s ∘ Sum.inl = (0 : J → ℝ) := funext h.first
  let v := w ∘ s ∘ Sum.inr
  have hv : ∀ i, 0 < v i := h.second
  have he (Z : M[L,ℂ]) : diagonal (signed v) * Z = Z * diagonal (signed v) ↔
      grade z * Z = Z * grade z :=
    central_congr _ (signed z) (signed_fibres hv h.positive h.fibres) Z
  rw [← (blocks s ℂ).injective.eq_iff,map_mul,map_mul,blocks_grade,h₁,grade_zero]
  exact (central_zero (signed v) (signed_nonzero hv) (blocks s ℂ X)).trans
    (exists_congr fun Y ↦ exists_congr fun Z ↦ and_congr_right fun _ ↦ he Z)

include h in
theorem join {X : M[I,ℂ]} {Y : M[J,ℂ]} {Z : M[L,ℂ]}
    (he : blocks s ℂ X = fromBlocks Y 0 0 Z) (hz : grade z * Z = Z * grade z) :
    grade w * X = X * grade w :=
  (h.centralizer X).mpr ⟨Y,Z,he,hz⟩

end Grading

end ClassicalFPP.SectionFive.Axes

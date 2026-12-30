import ClassicalFPP.SectionEightPositiveEigenspace

/-! Orthogonal skew adjoints in a paired basis. -/
noncomputable section
open Matrix
open scoped Classical Matrix
namespace ClassicalFPP.SectionEight.Active
open Areas
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "G" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ

def exchange (ι : Type) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks 0 1 1 0

local notation "Q" => exchange ι

theorem exchange_square : Q * Q = 1 := by
  rw [exchange,fromBlocks_multiply,← Matrix.fromBlocks_one (l := ι) (m := ι)]
  simp

theorem exchange_transpose : (Q)ᵀ = Q := by
  rw [exchange,fromBlocks_transpose,transpose_one,transpose_zero]

/-- Skew-adjointness for the symmetric bilinear form pairing the two rows. -/
def Skew (X : G) : Prop := Q * X * Q = -Xᵀ

theorem exchange_blocks (A B C D : M) :
    Q * fromBlocks A B C D * Q = fromBlocks D C B A := by
  simp only [exchange,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,
    Matrix.mul_one,zero_add,add_zero]

theorem skew_of_entries (X : G) (h : ∀ i j, X i j = -X j.swap i.swap) : Skew X := by
  unfold Skew
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X,exchange_blocks]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact h (.inr i) (.inr j)
  · exact h (.inr i) (.inl j)
  · exact h (.inl i) (.inr j)
  · exact h (.inl i) (.inl j)

theorem Frame.axis_skew (F : Frame ι) : Skew F.axis := by
  unfold Skew
  rw [Frame.axis,exchange_blocks,fromBlocks_transpose,transpose_zero,transpose_neg,
    F.form_transpose,fromBlocks_neg,neg_neg,neg_zero,neg_neg]

private theorem exchange_product (X Y : G) :
    Q * (X * Y) * Q = Q * X * Q * (Q * Y * Q) := by
  rw [Matrix.mul_assoc (Q * X) Q,← Matrix.mul_assoc Q (Q * Y),← Matrix.mul_assoc Q Q,
    exchange_square,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem trace_skew_triple {X Y Z : G} (hx : Skew X) (hy : Skew Y) (hz : Skew Z) :
    (X * Y * Z).trace = -(Z * Y * X).trace := by
  have h : (Q * (X * Y * Z) * Q).trace = (X * Y * Z).trace := by
    rw [trace_mul_comm,← Matrix.mul_assoc,exchange_square,Matrix.one_mul]
  unfold Skew at hx hy hz
  rw [← h,exchange_product,exchange_product,hx,hy,hz,
    Matrix.neg_mul (Xᵀ) (-Yᵀ),Matrix.mul_neg (Xᵀ) Yᵀ,neg_neg,Matrix.mul_neg,trace_neg,
    ← transpose_mul,← transpose_mul,trace_transpose,← Matrix.mul_assoc]

theorem trace_skew_triple_zero {X Y Z : G} (hx : Skew X) (hy : Skew Y) (hz : Skew Z)
    (h : X * Z = Z * X) : (X * Y * Z).trace = 0 := by
  have he := trace_skew_triple hx hy hz
  have hr : (Z * Y * X).trace = (X * Y * Z).trace := by
    rw [trace_mul_comm (Z * Y),← Matrix.mul_assoc,h,Matrix.mul_assoc Z,
      trace_mul_comm Z]
  rw [hr] at he
  linear_combination he / 2

end ClassicalFPP.SectionEight.Active

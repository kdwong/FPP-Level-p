import ClassicalFPP.SectionFourCentralOrdinaryComplexFiberCoalgebra
import ClassicalFPP.FiniteOrderPairCharacters

/-! The coordinate sign characters of the full actual ordinary Levi. -/

noncomputable section
open Matrix
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

abbrev centralOrdinaryLineIndices := {q : Fin (n - s) // s ≤ q.val}

/-- The original unpaired axes, in their original order. -/
def centralOrdinaryLineEquiv {j b : ℕ} (hlen : 2 * s + j + b = n) :
    Fin (j + b) ≃ centralOrdinaryLineIndices (n := n) s where
  toFun i := ⟨⟨s + i.val, by omega⟩, by change s ≤ s + i.val; omega⟩
  invFun q := ⟨q.val.val - s, by have hq := q.property; have hr := q.val.isLt; omega⟩
  left_inv i := by apply Fin.ext; simp only; omega
  right_inv q := by
    apply Subtype.ext
    apply Fin.ext
    simp only
    have hq := q.property
    omega

local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})

def centralOrdinaryLineAxis (q : centralOrdinaryLineIndices (n := n) s) : Fib q.val :=
  ⟨centralSplitAxisRepresentative s q.val,
    (centralSplitAxis_eq_iff s hs q.val _).mpr (Or.inl rfl)⟩

theorem centralOrdinaryLineAxis_unique (q : centralOrdinaryLineIndices (n := n) s)
    (i : Fib q.val) : i = centralOrdinaryLineAxis s hs q := by
  apply Subtype.ext
  rcases (centralSplitAxis_eq_iff s hs q.val i.val).mp i.property with h | ⟨h, _⟩
  · exact h
  · omega

/-- The actual universal matrix coefficient on an unpaired real line. -/
def centralOrdinaryLineCharacter (q : centralOrdinaryLineIndices (n := n) s) :
    GroupLike ℂ B := by
  let a := centralOrdinaryLineAxis s hs q
  letI : Unique (Fib q.val) := ⟨⟨a⟩, centralOrdinaryLineAxis_unique s hs q⟩
  have hd : (default : Fib q.val) = a := centralOrdinaryLineAxis_unique s hs q _
  refine ⟨centralOrdinaryComplexFiberCoefficient s hs q.val a a, ?_, ?_⟩
  · simpa using centralOrdinaryComplexFiberCoefficient_counit s hs q.val a a
  · simpa only [Finset.univ_unique, Finset.sum_singleton, hd] using
      centralOrdinaryComplexFiberCoefficient_comul s hs q.val a a

theorem centralOrdinaryLineCharacter_square
    (q : centralOrdinaryLineIndices (n := n) s) :
    (centralOrdinaryLineCharacter s hs q : B) ^ 2 = 1 := by
  let a := centralOrdinaryLineAxis s hs q
  letI : Unique (Fib q.val) := ⟨⟨a⟩, centralOrdinaryLineAxis_unique s hs q⟩
  have hd : (default : Fib q.val) = a := centralOrdinaryLineAxis_unique s hs q _
  have h := congrArg (fun M : Matrix (Fib q.val) (Fib q.val) B ↦ M a a)
    (centralOrdinaryComplexFiberCoefficient_orthogonal s hs q.val)
  simpa only [centralOrdinaryLineCharacter, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.univ_unique, Finset.sum_singleton, hd, Matrix.one_apply, if_pos rfl, ite_true, pow_two] using h

/-- A product of distinct coordinate signs on the original real lines. -/
def centralOrdinarySubsetSign
    (S : Finset (centralOrdinaryLineIndices (n := n) s)) : GroupLike ℂ B :=
  ∏ q ∈ S, centralOrdinaryLineCharacter s hs q

theorem centralOrdinarySubsetSign_square
    (S : Finset (centralOrdinaryLineIndices (n := n) s)) :
    (centralOrdinarySubsetSign s hs S : B) ^ 2 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [centralOrdinarySubsetSign]
  | @insert q S hq ih =>
      have hprod : centralOrdinarySubsetSign s hs (insert q S) =
          centralOrdinaryLineCharacter s hs q * centralOrdinarySubsetSign s hs S :=
        Finset.prod_insert hq
      rw [hprod]
      change ((centralOrdinaryLineCharacter s hs q : B) *
        (centralOrdinarySubsetSign s hs S : B)) ^ 2 = 1
      rw [mul_pow, centralOrdinaryLineCharacter_square, ih, one_mul]

end ClassicalFPP.SectionFour

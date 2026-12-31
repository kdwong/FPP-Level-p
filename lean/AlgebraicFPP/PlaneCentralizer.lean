import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDeformationWalls
import AlgebraicFPP.SpinChamberOperators

/-! Centralizer and positive relative roots for the mixed case of §7.
The symbol none denotes the space of dimension 2m+1 remaining after
removal of all hyperbolic pairs of planes. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSeven.SignedOrder
variable {r m : ℕ} {l : Fin r → ℕ} {x y : Fin r → ℝ} {h : ℝ} {d : Grade r}
local notation "Idx" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "I₀" => moving l x h

abbrev Spaces (r : ℕ) := Option (Fin r ⊕ Fin r)

def eigenvalue (x : Fin r → ℝ) : Spaces r → ℝ
  | none => 0
  | some p => w x p

/-- An equal positive exponent contributes one general linear factor.
The two signs distinguish the space and its contragredient. -/
def block (y : Fin r → ℝ) : Spaces r → Option (Bool × ℝ)
  | none => none
  | some (.inl i) => if y i = 0 then none else some (true,y i)
  | some (.inr i) => if y i = 0 then none else some (false,y i)

theorem eigen_eq (hn : ∀ i, 0 ≤ y i) (p q : Spaces r) :
    eigenvalue y p = eigenvalue y q ↔ block y p = block y q := by
  have hpos (a : Fin r) (ha : y a ≠ 0) := (hn a).lt_of_ne (Ne.symm ha)
  rcases p with _|(i|i) <;> rcases q with _|(j|j) <;>
    simp only [eigenvalue,weight_pos,weight_neg,block] <;>
    (try split_ifs) <;> simp_all [eq_comm (a := (0:ℝ))]
  all_goals
    rename_i ha hb
    linarith [hpos _ ha,hpos _ hb]

theorem block_zero (P : Planes m l x h) (t : Ray) (i : Fin r) :
    SignedOrder.line x (I₀) t i = 0 ↔ x i = 0 := by
  by_cases hi : i ∈ I₀
  · have h₁ := P.moving_nonzero hi t.property
    have h₂ := P.moving_nonzero hi (le_refl (0 : ℝ))
    simp only [SignedOrder.line,move,if_pos hi]
    constructor <;> intro <;> linarith
  simp [SignedOrder.line,move,hi]

theorem line_nonneg (P : Planes m l x h) (t : Ray) (i : Fin r) :
    0 ≤ SignedOrder.line x (I₀) t i := by
  unfold SignedOrder.line move
  apply add_nonneg (P.nonneg i)
  split
  · exact t.property
  exact le_rfl

theorem zero_constant (P : Planes m l x h) (t : Ray) (p : Spaces r) :
    eigenvalue (SignedOrder.line x (I₀) t) p = 0 ↔ eigenvalue x p = 0 := by
  rcases p with _|(i|i) <;> simp [eigenvalue,block_zero P]

private theorem neg_index (p : Idx) : ∃ q, ∀ z : Fin r → ℝ, w z q = -w z p := by
  rcases p with i|i
  · exact ⟨.inr i,by simp⟩
  exact ⟨.inl i,by simp⟩

theorem Dominant.relative (hd : Dominant y d) (p q : Spaces r)
    (hlt : eigenvalue d.val p < eigenvalue d.val q) : eigenvalue y p ≤ eigenvalue y q := by
  rcases p with _|p <;> rcases q with _|q
  · exact le_rfl
  · obtain ⟨q',hq⟩ := neg_index q
    change 0 < w d.val q at hlt
    have he := hd q' q (by rw [hq]; linarith)
    rw [hq] at he
    change 0 ≤ w y q
    linarith
  · obtain ⟨p',hp⟩ := neg_index p
    change w d.val p < 0 at hlt
    have he := hd p p' (by rw [hp]; linarith)
    rw [hp] at he
    change w y p ≤ 0
    linarith
  exact hd p q hlt

/-- Each root of the ordered nilradical either lies in the grouped
Levi or has strictly positive split parameter. This includes a root
between an isotropic plane and the orthogonal factor. -/
def StrictAfterGrouping (y : Fin r → ℝ) (d : Grade r) :=
  ∀ p q : Spaces r, eigenvalue d.val p < eigenvalue d.val q → block y p ≠ block y q →
    0 < eigenvalue y q - eigenvalue y p

theorem dominant_strict (hd : Dominant y d) (hn : ∀ i, 0 ≤ y i) :
    StrictAfterGrouping y d :=
  fun p q hlt hne ↦ sub_pos.mpr ((hd.relative p q hlt).lt_of_ne (mt (eigen_eq hn p q).mp hne))

#print axioms dominant_strict
#print axioms zero_constant
end ClassicalFPP.SectionSeven.SignedOrder

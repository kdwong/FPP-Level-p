import AlgebraicFPP.UnitaryDeterminantWeights
import AlgebraicFPP.UnitaryReplacedMinor

/-! Triangular evaluation of the signed cofactor terms. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R V : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V]
  (ι : R →ₐ[ℂ] Module.End ℂ V) {n : ℕ}

/-- A triangular evaluation identity. The integer in the diagonal
term counts the columns to the right of the diagonal entry. -/
def Triangular (M : Matrix (Fin n) (Fin n) R)
    (T : Fin n → Fin n → Module.End ℂ V) (f : V →ₗ[ℂ] ℂ) (c : ℂ) (x : Fin n → ℂ) : Prop :=
  ∀ i j, i ≤ j → ∀ w, f (ι (M i j) w) = f (T i j w) +
    if i = j then (x i + ((n - (i.val + 1) : ℕ) : ℂ) - c) * f w else 0

theorem signed_apply (k : ℕ) (a : R) (v : V) :
    ι ((-1 : R)^k * a) v = (-1 : ℂ)^k • (ι a v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,neg_one_mul,map_neg,LinearMap.neg_apply,ih,pow_succ',
      neg_one_mul,neg_smul]

variable {ι} {M : Matrix (Fin (n+1)) (Fin (n+1)) R}
  {T : Fin (n+1) → Fin (n+1) → Module.End ℂ V} {f : V →ₗ[ℂ] ℂ}
  {c : ℂ} {x : Fin (n+1) → ℂ} {v : V}

/-- The first term of the cofactor expansion includes the integer
shift equal to the number of the other columns. -/
theorem initial_term (h : Columns ι M T) (hv : Scalar T c v)
    (he : Triangular ι M T f c x) :
    f (ι (M 0 0 * (M.submatrix Fin.succ Fin.succ).det) v) =
      (x 0 + n) * f (ι (M.submatrix Fin.succ Fin.succ).det v) := by
  let A := M.submatrix Fin.succ Fin.succ
  have e := det_commutes ι A (T 0 0) (fun i j ↦
    (h 0 0 i.succ j.succ).trans (if_neg (Fin.succ_ne_zero j)))
  rw [Ring.lie_def,sub_eq_zero] at e
  have e' := LinearMap.congr_fun e v
  have hc : T 0 0 v = c • v := (hv 0 0).trans (if_pos rfl)
  simp only [Module.End.mul_apply,hc,map_smul,A] at e'
  rw [map_mul,Module.End.mul_apply,he _ _ le_rfl,if_pos rfl,e',map_smul,smul_eq_mul]
  simp only [Fin.val_zero,zero_add,Nat.add_sub_cancel]
  ring

/-- Each of the remaining summands equals the negative of the
initial minor evaluated on the same vector. -/
theorem other_term (h : Columns ι M T) (hv : Scalar T c v)
    (he : Triangular ι M T f c x) (j : Fin n) :
    f (ι ((-1 : R) ^ j.succ.val * M 0 j.succ *
      (M.submatrix Fin.succ j.succ.succAbove).det) v) =
      -f (ι (M.submatrix Fin.succ Fin.succ).det v) := by
  letI : NeZero n := ⟨(Fin.pos j).ne'⟩
  let A := M.submatrix Fin.succ j.succ.succAbove
  have hn : (0 : Fin (n+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  have hc := column ι A (T 0 j.succ) 0 (fun i ↦ M i.succ j.succ) (by
    intro a b
    rw [show A a b = M a.succ (j.succ.succAbove b) from rfl,h]
    simp only [Fin.succAbove_eq_zero_iff (Fin.succ_ne_zero j)])
  rw [Ring.lie_def] at hc
  have e := LinearMap.congr_fun hc v
  simp only [LinearMap.sub_apply,Module.End.mul_apply,hv 0 j.succ,if_neg hn,map_zero,sub_zero] at e
  rw [mul_assoc,signed_apply,map_smul,map_mul,Module.End.mul_apply,he _ _ (Fin.zero_le _),
    if_neg hn,add_zero,e,← map_smul,← signed_apply,replaced_minor,map_neg,LinearMap.neg_apply,
    map_neg]

end UnitaryDeterminant

end ClassicalFPP

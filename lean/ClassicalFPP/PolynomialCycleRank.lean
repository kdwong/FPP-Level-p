import ClassicalFPP.PolynomialCycleSpecialization
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section

open Polynomial Matrix

namespace ClassicalFPP

private theorem eval_ne_zero_near_zero (p : ℝ[X]) (h₀ : p.eval 0 ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → p.eval t ≠ 0 := by
  by_contra! h
  have hs : 0 ≤ (-(p ^ 2)).eval 0 := by
    apply polynomial_eval_zero_nonnegative
    intro ε hε
    obtain ⟨t, ht, hlt, hz⟩ := h ε hε
    exact ⟨t, ht, hlt, by simp [hz]⟩
  simp only [eval_neg, eval_pow] at hs
  nlinarith [sq_pos_of_ne_zero h₀]

section Rank

variable {K m n r : Type*} [Field K] [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]

private theorem compressed_mulVec_zero (M : Matrix m n K) (P : Matrix n r K) (Q : Matrix r m K)
    (hdet : (Q * M * P).det ≠ 0) (hrank : M.rank ≤ Fintype.card r) (x : n → K)
    (hx : Q *ᵥ (M *ᵥ x) = 0) : M *ᵥ x = 0 := by
  have hfull : (Q * M * P).rank = Fintype.card r := Matrix.rank_of_det_ne_zero hdet
  have hr : (Q * M).rank = M.rank :=
    le_antisymm (Matrix.rank_mul_le_right Q M)
      (hrank.trans (hfull.symm.le.trans (Matrix.rank_mul_le_left (Q * M) P)))
  let f := M.mulVecLin
  let g := (Q * M).mulVecLin
  have hle : f.ker ≤ g.ker := by
    intro y hy
    change M *ᵥ y = 0 at hy
    change (Q * M) *ᵥ y = 0
    rw [← mulVec_mulVec, hy, mulVec_zero]
  have he : f.ker = g.ker := by
    apply Submodule.eq_of_le_of_finrank_le hle
    have hf := LinearMap.finrank_range_add_finrank_ker f
    have hg := LinearMap.finrank_range_add_finrank_ker g
    have heq : Module.finrank K g.range = Module.finrank K f.range := hr
    omega
  have hx' : x ∈ g.ker := by
    change (Q * M) *ᵥ x = 0
    rwa [← mulVec_mulVec]
  change x ∈ f.ker
  rwa [he]

private theorem exists_compression (M : Matrix m n K) :
    ∃ P : Matrix n (Fin M.rank) K, ∃ Q : Matrix (Fin M.rank) m K, Q * M * P = 1 := by
  classical
  let f := M.mulVecLin
  let e : LinearMap.range f ≃ₗ[K] (Fin M.rank → K) :=
    (Module.finBasis K (LinearMap.range f)).equivFun
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨q, hq⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  let P := LinearMap.toMatrix' (s.comp e.symm.toLinearMap)
  let Q := LinearMap.toMatrix' (e.toLinearMap.comp q)
  refine ⟨P, Q, ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  change (Q * M * P) *ᵥ x = (1 : Matrix (Fin M.rank) (Fin M.rank) K) *ᵥ x
  rw [← mulVec_mulVec, ← mulVec_mulVec, Matrix.one_mulVec]
  change (LinearMap.toMatrix' (e.toLinearMap.comp q)) *ᵥ
    (M *ᵥ ((LinearMap.toMatrix' (s.comp e.symm.toLinearMap)) *ᵥ x)) = x
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  change e (q (f (s (e.symm x)))) = x
  have hf : f (s (e.symm x)) = (e.symm x : m → K) :=
    congrArg Subtype.val (LinearMap.congr_fun hs (e.symm x))
  have hq' : q (e.symm x : m → K) = e.symm x := LinearMap.congr_fun hq (e.symm x)
  rw [hf, hq', e.apply_symm_apply]

end Rank

/-- In a bounded cochain complex exact away from degree `s`, the dimensions
of the terms determine the ranks of all differentials. -/
theorem differentialRanks_eq_of_exact_off_degree
    {K : Type*} [Field K] (V : ℕ → Type*) [∀ j, AddCommGroup (V j)]
    [∀ j, Module K (V j)] [∀ j, FiniteDimensional K (V j)]
    (d e : ∀ j, V j →ₗ[K] V (j + 1)) {s n : ℕ} (hsn : s ≤ n)
    (h₀ : 0 < s → (d 0).ker = ⊥ ∧ (e 0).ker = ⊥)
    (hn : d n = 0 ∧ e n = 0)
    (hex : ∀ j, j + 1 ≤ n → j + 1 ≠ s →
      (d j).range = (d (j + 1)).ker ∧ (e j).range = (e (j + 1)).ker) :
    ∀ j ≤ n, Module.finrank K (d j).range = Module.finrank K (e j).range := by
  let r (a : ∀ j, V j →ₗ[K] V (j + 1)) (j : ℕ) := Module.finrank K (a j).range
  have hsum (j : ℕ) (hj : j + 1 ≤ n) (hne : j + 1 ≠ s) :
      r d (j + 1) + r d j = r e (j + 1) + r e j := by
    obtain ⟨hd, he⟩ := hex j hj hne
    dsimp only [r]
    rw [hd, he, LinearMap.finrank_range_add_finrank_ker, LinearMap.finrank_range_add_finrank_ker]
  have hbelow (j : ℕ) (hj : j < s) : r d j = r e j := by
    induction j with
    | zero =>
      obtain ⟨hd, he⟩ := h₀ hj
      have hd' := (d 0).finrank_range_add_finrank_ker
      have he' := (e 0).finrank_range_add_finrank_ker
      rw [hd, finrank_bot, add_zero] at hd'
      rw [he, finrank_bot, add_zero] at he'
      exact hd'.trans he'.symm
    | succ j ih =>
      have h := hsum j (hj.le.trans hsn) (ne_of_lt hj)
      rw [ih (Nat.lt_of_succ_lt hj)] at h
      exact Nat.add_right_cancel h
  intro j hj
  change r d j = r e j
  by_cases h : j < s
  · exact hbelow j h
  refine Nat.decreasingInduction' (P := fun k ↦ r d k = r e k) (fun k hk hjk he ↦ ?_) hj ?_
  · have hsum' := hsum k (Nat.succ_le_of_lt hk) (by omega)
    rw [he] at hsum'
    exact Nat.add_left_cancel hsum'
  · exact congrArg (fun a : V n →ₗ[K] V (n + 1) ↦ Module.finrank K a.range)
      (hn.1.trans hn.2.symm)

private theorem eval_constant_matrix {i j : Type*} (M : Matrix i j ℝ) (t : ℝ) :
    (M.map C).map (evalRingHom t) = M :=
  Matrix.ext fun _ _ ↦ eval_C

private theorem eval_matrix_mul {i j k : Type*} [Fintype j] (A : Matrix i j ℝ[X])
    (B : Matrix j k ℝ[X]) (t : ℝ) :
    (A * B).map (evalRingHom t) = A.map (evalRingHom t) * B.map (evalRingHom t) :=
  Matrix.ext fun x z ↦ RingHom.map_matrix_mul A B x z (evalRingHom t)

variable {m n : Type*} [Fintype m] [Fintype n]

/-- If the rank of the differential does not increase at arbitrarily small positive
parameters where the pairing is nonnegative on cycles, that nonnegativity specializes. -/
theorem polynomial_cycle_pairing_nonnegative_of_rank_le
    (M : Matrix m n ℝ[X]) (B : Matrix n n ℝ[X])
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧
      (M.map (evalRingHom t)).rank ≤ (M.map (evalRingHom 0)).rank ∧
      (∀ x : n → ℝ, M.map (evalRingHom t) *ᵥ x = 0 →
        0 ≤ x ⬝ᵥ (B.map (evalRingHom t) *ᵥ x)))
    (v : n → ℝ) (hv : M.map (evalRingHom 0) *ᵥ v = 0) :
    0 ≤ v ⬝ᵥ (B.map (evalRingHom 0) *ᵥ v) := by
  classical
  let M₀ := M.map (evalRingHom 0)
  let r := Fin M₀.rank
  obtain ⟨P, Q, hq⟩ := exists_compression M₀
  let Pp : Matrix n r ℝ[X] := P.map C
  let Qp : Matrix r m ℝ[X] := Q.map C
  let p := (Qp * M * Pp).det
  have hmap (t : ℝ) :
      (Qp * M * Pp).map (evalRingHom t) = Q * M.map (evalRingHom t) * P := by
    rw [eval_matrix_mul, eval_matrix_mul, eval_constant_matrix Q, eval_constant_matrix P]
  have hp (t : ℝ) : p.eval t = (Q * M.map (evalRingHom t) * P).det := by
    change evalRingHom t (Qp * M * Pp).det = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det (hmap t)
  have hminor : p.eval 0 ≠ 0 := by
    rw [hp, show Q * M.map (evalRingHom 0) * P = 1 from hq, det_one]
    exact one_ne_zero
  obtain ⟨δ, hδ, hn⟩ := eval_ne_zero_near_zero p hminor
  refine polynomial_cycle_pairing_nonnegative_at_zero M Pp Qp B hminor (fun ε hε ↦ ?_) v hv
  obtain ⟨t, ht, hmin, hr, hpos⟩ := h (min ε δ) (lt_min hε hδ)
  have hdet : (Q * M.map (evalRingHom t) * P).det ≠ 0 :=
    (hp t) ▸ hn t ht (hmin.trans_le (min_le_right _ _))
  refine ⟨t, ht, hmin.trans_le (min_le_left _ _), ?_, hpos⟩
  have hr' : (M.map (evalRingHom t)).rank ≤ Fintype.card r := hr.trans_eq (Fintype.card_fin _).symm
  have hc := compressed_mulVec_zero (M.map (evalRingHom t)) P Q hdet hr'
  rw [eval_constant_matrix Q]
  exact hc

end ClassicalFPP


import ClassicalFPP.SectionFourPlaneLevi
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The low compact weights of the algebraic rank-one standard module. -/

noncomputable section

open Finsupp

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

local notation "V" => (ℤ →₀ ℂ)

/-- The compact weight vector indexed by $r$ has weight $a+2r$ in
the principal series of parity $a$. -/
def rankOneCompactWeightVector (r : ℤ) : V := Finsupp.single r 1

/-- The raising operator in the normalized algebraic compact model. -/
def rankOneCompactRaise (a : ℤ) (u : ℂ) : V →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ fun r ↦
    ((u + ((a + 2 * r : ℤ) : ℂ) + 1) / 2) • rankOneCompactWeightVector (r + 1)

/-- The lowering operator in the normalized algebraic compact model. -/
def rankOneCompactLower (a : ℤ) (u : ℂ) : V →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ fun r ↦
    ((u - ((a + 2 * r : ℤ) : ℂ) + 1) / 2) • rankOneCompactWeightVector (r - 1)

@[simp] theorem rankOneCompactRaise_weightVector (a : ℤ) (u : ℂ) (r : ℤ) :
    rankOneCompactRaise a u (rankOneCompactWeightVector r) =
      ((u + ((a + 2 * r : ℤ) : ℂ) + 1) / 2) • rankOneCompactWeightVector (r + 1) := by
  simp [rankOneCompactRaise, rankOneCompactWeightVector]

@[simp] theorem rankOneCompactLower_weightVector (a : ℤ) (u : ℂ) (r : ℤ) :
    rankOneCompactLower a u (rankOneCompactWeightVector r) =
      ((u - ((a + 2 * r : ℤ) : ℂ) + 1) / 2) • rankOneCompactWeightVector (r - 1) := by
  simp [rankOneCompactLower, rankOneCompactWeightVector]

/-- At a strictly positive real exponent the compact weight indexed by
zero generates the algebraic rank-one module. Thus a morphism commuting
with raising and lowering is fixed by its value on that weight. -/
theorem rankOneCompact_hom_eq_of_lowest {W : Type*} [AddCommGroup W] [Module ℂ W]
    (a : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) (u : ℝ) (hu : 0 < u)
    (E F : W →ₗ[ℂ] W) (A B : V →ₗ[ℂ] W)
    (hAplus : A.comp (rankOneCompactRaise a u) = E.comp A)
    (hBplus : B.comp (rankOneCompactRaise a u) = E.comp B)
    (hAminus : A.comp (rankOneCompactLower a u) = F.comp A)
    (hBminus : B.comp (rankOneCompactLower a u) = F.comp B)
    (h₀ : A (rankOneCompactWeightVector 0) = B (rankOneCompactWeightVector 0)) : A = B := by
  have hEq (X : V →ₗ[ℂ] V) (Y : W →ₗ[ℂ] W) (hA : A.comp X = Y.comp A) (hB : B.comp X = Y.comp B)
      (r s : ℤ) (c : ℂ) (hc : c ≠ 0)
      (hX : X (rankOneCompactWeightVector r) = c • rankOneCompactWeightVector s)
      (hr : A (rankOneCompactWeightVector r) = B (rankOneCompactWeightVector r)) :
      A (rankOneCompactWeightVector s) = B (rankOneCompactWeightVector s) := by
    have h := (LinearMap.congr_fun hA (rankOneCompactWeightVector r)).trans
      ((congrArg Y hr).trans (LinearMap.congr_fun hB (rankOneCompactWeightVector r)).symm)
    change A (X (rankOneCompactWeightVector r)) = B (X (rankOneCompactWeightVector r)) at h
    rw [hX, map_smul, map_smul] at h
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using congrArg (fun z : W ↦ c⁻¹ • z) h
  have hrank (r : ℤ) : A (rankOneCompactWeightVector r) = B (rankOneCompactWeightVector r) := by
    refine r.inductionOn' 0 h₀ ?_ ?_
    · intro r hr ih
      apply hEq _ _ hAplus hBplus r (r + 1)
        (((u : ℂ) + ((a + 2 * r : ℤ) : ℂ) + 1) / 2) _ (rankOneCompactRaise_weightVector a u r) ih
      have hs : 0 ≤ ((a + 2 * r : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ a + 2 * r by omega)
      exact div_ne_zero (by exact_mod_cast (show u + ((a + 2 * r : ℤ) : ℝ) + 1 ≠ 0 by linarith)) (by norm_num)
    · intro r hr ih
      apply hEq _ _ hAminus hBminus r (r - 1)
        (((u : ℂ) - ((a + 2 * r : ℤ) : ℂ) + 1) / 2) _ (rankOneCompactLower_weightVector a u r) ih
      have hs : ((a + 2 * r : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (show a + 2 * r ≤ 1 by omega)
      exact div_ne_zero (by exact_mod_cast (show u - ((a + 2 * r : ℤ) : ℝ) + 1 ≠ 0 by linarith)) (by norm_num)
  apply Finsupp.lhom_ext'
  intro r
  apply LinearMap.ext_ring
  exact hrank r

private theorem rankOneCompact_step (A X Y : V →ₗ[ℂ] V) (v w : V)
    (a b : ℂ) (ha : a ≠ 0) (hA : A.comp X = Y.comp A)
    (hv : A v = v) (hX : X v = a • w) (hY : Y v = b • w) :
    A w = (b / a) • w := by
  have h := LinearMap.congr_fun hA v
  change A (X v) = Y (A v) at h
  rw [hX, map_smul, hv, hY] at h
  calc
    A w = a⁻¹ • (a • A w) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    _ = (b / a) • w := by rw [h, smul_smul, div_eq_mul_inv, mul_comm]

/-- For the even line exchange, normalization on weight zero determines
the operator on both adjacent weights $2$ and $-2$. -/
theorem rankOneCompact_even_transition (u : ℂ) (hu : u + 1 ≠ 0)
    (A : V →ₗ[ℂ] V) (h0 : A (rankOneCompactWeightVector 0) = rankOneCompactWeightVector 0)
    (hplus : A.comp (rankOneCompactRaise 0 u) = (rankOneCompactRaise 0 (-u)).comp A)
    (hminus : A.comp (rankOneCompactLower 0 u) = (rankOneCompactLower 0 (-u)).comp A) :
    A (rankOneCompactWeightVector 1) = ((1 - u) / (1 + u)) • rankOneCompactWeightVector 1 ∧
      A (rankOneCompactWeightVector (-1)) = ((1 - u) / (1 + u)) • rankOneCompactWeightVector (-1) := by
  have hden : (u + 1) / 2 ≠ 0 := div_ne_zero hu (by norm_num)
  have hratio : ((-u + 1) / 2) / ((u + 1) / 2) = (1 - u) / (1 + u) := by
    rw [show -u + 1 = 1 - u by ring, add_comm u 1]
    field_simp
  constructor
  · have h := rankOneCompact_step A _ _ (rankOneCompactWeightVector 0)
      (rankOneCompactWeightVector 1) ((u + 1) / 2) ((-u + 1) / 2) hden hplus h0 (by simp) (by simp)
    rwa [hratio] at h
  · have h := rankOneCompact_step A _ _ (rankOneCompactWeightVector 0)
      (rankOneCompactWeightVector (-1)) ((u + 1) / 2) ((-u + 1) / 2) hden hminus h0 (by simp) (by simp)
    rwa [hratio] at h

/-- For opposite parities, the lowest compact weights are $1$ and $-1$.
At a nonzero exponent the lowering identity determines the second from
the normalization on the first. -/
theorem rankOneCompact_odd_transition (u : ℂ) (hu : u ≠ 0)
    (A : V →ₗ[ℂ] V) (h1 : A (rankOneCompactWeightVector 0) = rankOneCompactWeightVector 0)
    (hminus : A.comp (rankOneCompactLower 1 u) = (rankOneCompactLower 1 (-u)).comp A) :
    A (rankOneCompactWeightVector (-1)) = -rankOneCompactWeightVector (-1) := by
  have hden : u / 2 ≠ 0 := div_ne_zero hu (by norm_num)
  have h := rankOneCompact_step A _ _ (rankOneCompactWeightVector 0)
    (rankOneCompactWeightVector (-1)) (u / 2) ((-u) / 2) hden hminus h1 (by simp) (by simp)
  simpa [neg_div, hden] using h

/-- A diagonal operator with nonzero eigenvalues on the indicated
compact weights is injective on their span. -/
theorem rankOneCompact_injOn_weightSpan (A : V →ₗ[ℂ] V)
    (S : Set ℤ) (c : ℤ → ℂ) (hc : ∀ r ∈ S, c r ≠ 0)
    (hA : ∀ r ∈ S, A (rankOneCompactWeightVector r) = c r • rankOneCompactWeightVector r) :
    Set.InjOn A (Submodule.span ℂ (rankOneCompactWeightVector '' S)) := by
  let B : V →ₗ[ℂ] V := Finsupp.linearCombination ℂ fun r ↦
    (c r)⁻¹ • rankOneCompactWeightVector r
  have hB (r : ℤ) :
      B (rankOneCompactWeightVector r) = (c r)⁻¹ • rankOneCompactWeightVector r := by
    simp [B, rankOneCompactWeightVector]
  have hker : Submodule.span ℂ (rankOneCompactWeightVector '' S) ≤
      (B.comp A - LinearMap.id).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, hr, rfl⟩
    change B (A (rankOneCompactWeightVector r)) - rankOneCompactWeightVector r = 0
    rw [hA r hr, map_smul, hB, smul_smul, mul_inv_cancel₀ (hc r hr), one_smul, sub_self]
  have hBA (v : V) (hv : v ∈ Submodule.span ℂ (rankOneCompactWeightVector '' S)) :
      B (A v) = v := by
    have h := hker hv
    change B (A v) - v = 0 at h
    exact sub_eq_zero.mp h
  intro v hv w hw h
  rw [← hBA v hv, ← hBA w hw, h]

/-- At an exponent away from the two even transition walls, the
normalized algebraic operator is injective on weights $-2,0,2$. -/
theorem rankOneCompact_even_injOn (u : ℂ) (hu : u + 1 ≠ 0) (hgap : u ≠ 1)
    (A : V →ₗ[ℂ] V) (h0 : A (rankOneCompactWeightVector 0) = rankOneCompactWeightVector 0)
    (hplus : A.comp (rankOneCompactRaise 0 u) = (rankOneCompactRaise 0 (-u)).comp A)
    (hminus : A.comp (rankOneCompactLower 0 u) = (rankOneCompactLower 0 (-u)).comp A) :
    Set.InjOn A (Submodule.span ℂ (rankOneCompactWeightVector '' ({-1,0,1} : Set ℤ))) := by
  obtain ⟨hp, hm⟩ := rankOneCompact_even_transition u hu A h0 hplus hminus
  let c (r : ℤ) := if r = 0 then (1 : ℂ) else (1 - u) / (1 + u)
  have hc : (1 - u) / (1 + u) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (Ne.symm hgap)) (by simpa only [add_comm] using hu)
  apply rankOneCompact_injOn_weightSpan A _ c
  · intro r _
    by_cases hr : r = 0 <;> simp [c, hr, hc]
  · intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · simpa [c] using hm
    · simpa [c] using h0
    · simpa [c] using hp

/-- For opposite line parities the normalized algebraic operator
is injective on the sum of the two lowest compact weights. -/
theorem rankOneCompact_odd_injOn (u : ℂ) (hu : u ≠ 0)
    (A : V →ₗ[ℂ] V) (h1 : A (rankOneCompactWeightVector 0) = rankOneCompactWeightVector 0)
    (hminus : A.comp (rankOneCompactLower 1 u) = (rankOneCompactLower 1 (-u)).comp A) :
    Set.InjOn A (Submodule.span ℂ (rankOneCompactWeightVector '' ({-1,0} : Set ℤ))) := by
  have hm := rankOneCompact_odd_transition u hu A h1 hminus
  let c (r : ℤ) := if r = 0 then (1 : ℂ) else -1
  apply rankOneCompact_injOn_weightSpan A _ c
  · intro r _
    by_cases hr : r = 0 <;> simp [c, hr]
  · intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simpa [c] using hm
    · simpa [c] using h1
/-- The compact Cartan element divided by the imaginary unit acts
by the integer compact weight. -/
def rankOneCompactCartan (a : ℤ) : V →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ fun r ↦
    ((a + 2 * r : ℤ) : ℂ) • rankOneCompactWeightVector r

/-- Evaluation on the identity in the algebraic compact model. -/
def rankOneCompactEvaluation : V →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun _ ↦ 1

@[simp] theorem rankOneCompactEvaluation_weightVector (r : ℤ) :
    rankOneCompactEvaluation (rankOneCompactWeightVector r) = 1 := by
  simp [rankOneCompactEvaluation, rankOneCompactWeightVector]

@[simp] theorem rankOneCompactCartan_weightVector (a r : ℤ) :
    rankOneCompactCartan a (rankOneCompactWeightVector r) =
      ((a + 2 * r : ℤ) : ℂ) • rankOneCompactWeightVector r := by
  simp [rankOneCompactCartan, rankOneCompactWeightVector]

/-- The split Cartan acts on evaluation by $u+1$. The nilradical
acts trivially on the inducing line. These are the normalized
parabolic relations in the algebraic compact model. -/
theorem rankOneCompact_normalized_evaluation (a : ℤ) (u : ℂ) :
    rankOneCompactEvaluation.comp (rankOneCompactRaise a u + rankOneCompactLower a u) =
      (u + 1) • rankOneCompactEvaluation ∧
    rankOneCompactEvaluation.comp
        (rankOneCompactRaise a u - rankOneCompactLower a u - rankOneCompactCartan a) = 0 := by
  constructor <;> apply Finsupp.lhom_ext' <;> intro r <;> apply LinearMap.ext_ring
  · change rankOneCompactEvaluation
        ((rankOneCompactRaise a u + rankOneCompactLower a u) (rankOneCompactWeightVector r)) =
      ((u + 1) • rankOneCompactEvaluation) (rankOneCompactWeightVector r)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      rankOneCompactRaise_weightVector, rankOneCompactLower_weightVector,
      rankOneCompactEvaluation_weightVector, smul_eq_mul, mul_one]
    ring
  · change rankOneCompactEvaluation
        ((rankOneCompactRaise a u - rankOneCompactLower a u - rankOneCompactCartan a)
          (rankOneCompactWeightVector r)) = 0
    simp only [LinearMap.sub_apply, map_sub, map_smul, rankOneCompactRaise_weightVector,
      rankOneCompactLower_weightVector, rankOneCompactCartan_weightVector,
      rankOneCompactEvaluation_weightVector, smul_eq_mul, mul_one]
    ring

/-- The three algebraic operators satisfy the standard
$mathfrak{sl}_2$ commutator relations. -/
theorem rankOneCompact_lie_relations (a : ℤ) (u : ℂ) :
    let E := rankOneCompactRaise a u
    let F := rankOneCompactLower a u
    let H := rankOneCompactCartan a
    E.comp F - F.comp E = H ∧
      H.comp E - E.comp H = (2 : ℂ) • E ∧
      H.comp F - F.comp H = (-2 : ℂ) • F := by
  intro E F H
  refine ⟨?_, ?_, ?_⟩ <;>
    apply Finsupp.lhom_ext' <;> intro r <;> apply LinearMap.ext_ring
  · change E (F (rankOneCompactWeightVector r)) - F (E (rankOneCompactWeightVector r)) =
      H (rankOneCompactWeightVector r)
    simp only [E, F, H, rankOneCompactRaise_weightVector, rankOneCompactLower_weightVector,
      rankOneCompactCartan_weightVector, map_smul, smul_smul, sub_add_cancel, add_sub_cancel_right]
    rw [← sub_smul]
    apply congrArg (fun z : ℂ ↦ z • rankOneCompactWeightVector r)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_one]
    ring
  · change H (E (rankOneCompactWeightVector r)) - E (H (rankOneCompactWeightVector r)) =
      (2 : ℂ) • E (rankOneCompactWeightVector r)
    simp only [E, H, rankOneCompactCartan_weightVector, rankOneCompactRaise_weightVector,
      map_smul, smul_smul]
    rw [← sub_smul]
    apply congrArg (fun z : ℂ ↦ z • rankOneCompactWeightVector (r + 1))
    simp only [Int.cast_add, Int.cast_mul, Int.cast_one]
    ring
  · change H (F (rankOneCompactWeightVector r)) - F (H (rankOneCompactWeightVector r)) =
      (-2 : ℂ) • F (rankOneCompactWeightVector r)
    simp only [F, H, rankOneCompactCartan_weightVector, rankOneCompactLower_weightVector,
      map_smul, smul_smul]
    rw [← sub_smul]
    apply congrArg (fun z : ℂ ↦ z • rankOneCompactWeightVector (r - 1))
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_one]
    ring
/-- In a rank-one algebraic compact realization, the normalized parabolic
differential and the one-dimensional compact weight spaces determine both
noncompact root operators. The three operators are expressed in the basis
whose vectors evaluate to $1$ in the inducing line. -/
theorem rankOneCompact_actions_of_evaluation
    {S : Type*} [AddCommGroup S] [Module ℂ S] (a : ℤ) (u : ℂ)
    (e : (ℤ →₀ ℂ) ≃ₗ[ℂ] S) (E F H : Module.End ℂ S) (ε : S →ₗ[ℂ] ℂ)
    (he : ∀ r, ε (e (rankOneCompactWeightVector r)) = 1)
    (hH : H.comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactCartan a))
    (hE : H.comp E - E.comp H = (2 : ℂ) • E)
    (hF : H.comp F - F.comp H = (-2 : ℂ) • F)
    (hsplit : ε.comp (E + F) = (u + 1) • ε)
    (hrad : ε.comp (E - F - H) = 0) :
    E.comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactRaise a u) ∧
    F.comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactLower a u) := by
  let j := fun r ↦ e (rankOneCompactWeightVector r)
  let w := fun r : ℤ ↦ ((a + 2 * r : ℤ) : ℂ)
  have H_j (r : ℤ) : H (j r) = w r • j r := by
    simpa only [j, w, LinearMap.comp_apply, LinearEquiv.coe_coe,
      rankOneCompactCartan_weightVector, map_smul] using
      LinearMap.congr_fun hH (rankOneCompactWeightVector r)
  have uniq (r : ℤ) (v : S) (hv : H v = w r • v) : v = ε v • j r := by
    let f := e.symm v
    have hf : rankOneCompactCartan a f = w r • f := by
      apply e.injective
      have hh := LinearMap.congr_fun hH f
      change H (e f) = e (rankOneCompactCartan a f) at hh
      rw [← hh, map_smul]
      simpa only [f, LinearEquiv.apply_symm_apply] using hv
    have hcoeff (s : ℤ) : (w s - w r) * f s = 0 := by
      have hp (x : ℤ →₀ ℂ) :
          rankOneCompactCartan a x s = w s * x s := by
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy =>
          simp only [map_add, Finsupp.add_apply, hx, hy, mul_add]
        | single t c =>
          rw [show Finsupp.single t c = c • rankOneCompactWeightVector t by
            simp [rankOneCompactWeightVector, Finsupp.smul_single]]
          simp only [map_smul, rankOneCompactCartan_weightVector, Finsupp.smul_apply,
            smul_eq_mul]
          by_cases hst : s = t
          · subst t
            dsimp [w]
            ring
          · simp [rankOneCompactWeightVector, Finsupp.single_eq_of_ne hst]
      rw [sub_mul, ← hp f]
      exact sub_eq_zero.mpr (congrArg (fun x : ℤ →₀ ℂ ↦ x s) hf)
    have hf' : f = f r • rankOneCompactWeightVector r := by
      ext s
      by_cases hr : s = r
      · subst s
        simp [rankOneCompactWeightVector]
      · have hn : w s - w r ≠ 0 := by
          intro hz
          have hs : a + 2 * s = a + 2 * r :=
            Int.cast_injective (α := ℂ) (sub_eq_zero.mp hz)
          exact hr (by omega)
        have hs := (mul_eq_zero.mp (hcoeff s)).resolve_left hn
        simp [rankOneCompactWeightVector, Finsupp.single_eq_of_ne hr, hs]
    have hv' : v = f r • j r := by
      have h := congrArg e hf'
      simpa only [f, j, LinearEquiv.apply_symm_apply, map_smul] using h
    have hc : ε v = f r := by
      conv_lhs => rw [hv', map_smul, he, smul_eq_mul, mul_one]
    rw [hc]
    exact hv'
  have E_j (r : ℤ) : H (E (j r)) = w (r + 1) • E (j r) := by
    have h := LinearMap.congr_fun hE (j r)
    change H (E (j r)) - E (H (j r)) = (2 : ℂ) • E (j r) at h
    rw [H_j, map_smul, sub_eq_iff_eq_add, ← add_smul] at h
    convert h using 2
    simp [w, Int.cast_add, Int.cast_mul]
    ring
  have F_j (r : ℤ) : H (F (j r)) = w (r - 1) • F (j r) := by
    have h := LinearMap.congr_fun hF (j r)
    change H (F (j r)) - F (H (j r)) = (-2 : ℂ) • F (j r) at h
    rw [H_j, map_smul, sub_eq_iff_eq_add, ← add_smul] at h
    convert h using 2
    simp [w, Int.cast_add, Int.cast_sub, Int.cast_mul]
    ring
  have sc (r : ℤ) : ε (E (j r)) = (u + w r + 1) / 2 ∧
      ε (F (j r)) = (u - w r + 1) / 2 := by
    have h1 := LinearMap.congr_fun hsplit (j r)
    have h2 := LinearMap.congr_fun hrad (j r)
    change ε (E (j r) + F (j r)) = (u + 1) * ε (j r) at h1
    change ε (E (j r) - F (j r) - H (j r)) = 0 at h2
    have heval : ε (j r) = 1 := he r
    simp only [map_add, heval, mul_one] at h1
    simp only [map_sub, H_j, map_smul, heval, smul_eq_mul, mul_one] at h2
    exact ⟨by linear_combination (h1 + h2) / 2, by linear_combination (h1 - h2) / 2⟩
  constructor <;> apply Finsupp.lhom_ext' <;> intro r <;> apply LinearMap.ext_ring
  · change E (j r) = e (rankOneCompactRaise a u (rankOneCompactWeightVector r))
    rw [uniq _ _ (E_j r), (sc r).1, rankOneCompactRaise_weightVector, map_smul]
  · change F (j r) = e (rankOneCompactLower a u (rankOneCompactWeightVector r))
    rw [uniq _ _ (F_j r), (sc r).2, rankOneCompactLower_weightVector, map_smul]

/-- Compact Frobenius reciprocity for a single character normalizes a
basis vector at each weight. The direct sum of the compact weight spaces
then identifies the module with the algebraic rank-one compact space. -/
theorem exists_rankOneCompact_basis_of_evaluation
    {S : Type*} [AddCommGroup S] [Module ℂ S]
    (a : ℤ) (H : Module.End ℂ S) (ε : S →ₗ[ℂ] ℂ)
    (hspan : (⨆ r : ℤ, H.eigenspace (((a + 2 * r : ℤ) : ℂ))) = ⊤)
    (hev : ∀ r : ℤ, Function.Bijective
      (ε.comp (H.eigenspace (((a + 2 * r : ℤ) : ℂ))).subtype)) :
    ∃ e : (ℤ →₀ ℂ) ≃ₗ[ℂ] S,
      (∀ r, ε (e (rankOneCompactWeightVector r)) = 1) ∧
      H.comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactCartan a) := by
  let w := fun r : ℤ ↦ ((a + 2 * r : ℤ) : ℂ)
  choose j hj using fun r : ℤ ↦ (hev r).surjective 1
  let v : ℤ → S := fun r ↦ (j r).val
  have hε (r : ℤ) : ε (v r) = 1 := hj r
  have hv (r : ℤ) : H (v r) = w r • v r :=
    (Module.End.mem_eigenspace_iff.mp (j r).property)
  have hw : Function.Injective w := by
    intro r s hs
    have he : a + 2 * r = a + 2 * s := Int.cast_injective (α := ℂ) hs
    omega
  have hlin : LinearIndependent ℂ v := H.eigenvectors_linearIndependent' w hw v fun r ↦
    ⟨(j r).property, fun hz ↦ by simpa only [hz, map_zero, zero_ne_one] using hε r⟩
  have hgen : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rw [← hspan]
    refine iSup_le fun r x hx ↦ ?_
    have heq : (⟨x, hx⟩ : H.eigenspace (w r)) = ε x • j r := by
      apply (hev r).injective
      change ε x = ε (ε x • v r)
      rw [map_smul, hε, smul_eq_mul, mul_one]
    have hval : x = ε x • v r := congrArg Subtype.val heq
    rw [hval]
    exact (Submodule.span ℂ (Set.range v)).smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
  let b : Module.Basis ℤ ℂ S := Module.Basis.mk hlin hgen
  have hb (r : ℤ) : b.repr.symm (rankOneCompactWeightVector r) = v r := by
    simp [rankOneCompactWeightVector, b]
  refine ⟨b.repr.symm, fun r ↦ (congrArg ε (hb r)).trans (hε r), ?_⟩
  apply Finsupp.lhom_ext'
  intro r
  apply LinearMap.ext_ring
  change H (b.repr.symm (rankOneCompactWeightVector r)) =
    b.repr.symm (rankOneCompactCartan a (rankOneCompactWeightVector r))
  rw [rankOneCompactCartan_weightVector, map_smul, hb, hv]

section MatrixRealization

open RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

/-- On any compact weight vector, the inducing evaluation of the two
noncompact root actions is read directly from the normalized upper
triangular differential. -/
theorem rankOne_evaluated_root_actions
    {S : Type*} [AddCommGroup S] [Module ℂ S] (u k : ℂ)
    (Γ : planeLie →ₗ⁅ℂ⁆ Module.End ℂ S) (ε : S →ₗ[ℂ] ℂ)
    (hp : ∀ Y : planeLie, Y.val 1 0 = 0 →
      ε.comp (Γ Y) = ((u + 1) * Y.val 0 0) • ε)
    (x : S) (hx : Γ planeH x = k • x) :
    ε (Γ planeE x) = ((u + k + 1) / 2) * ε x ∧
      ε (Γ planeF x) = ((u - k + 1) / 2) * ε x := by
  have hs := LinearMap.congr_fun (hp (planeE + planeF) (by
    change Complex.I / 2 + -Complex.I / 2 = 0
    ring)) x
  have hr := LinearMap.congr_fun (hp (planeE - planeF - planeH) (by
    change Complex.I / 2 - (-Complex.I / 2) - Complex.I = 0
    ring)) x
  have hd : (planeE + planeF).val 0 0 = 1 := by
    change (1 : ℂ) / 2 + 1 / 2 = 1
    ring
  have h₀ : (planeE - planeF - planeH).val 0 0 = 0 := by
    change (1 : ℂ) / 2 - 1 / 2 - 0 = 0
    ring
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, hd, map_add,
    LinearMap.add_apply, mul_one] at hs
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, h₀, map_sub,
    LinearMap.sub_apply, hx, map_smul, mul_zero, zero_mul] at hr
  constructor
  · linear_combination (hs + hr) / 2
  · linear_combination (hs - hr) / 2

/-- The evaluated root identities also hold with values in a
spectator module. Apply the scalar formula to every linear functional
on the inducing fibre. -/
theorem rankOne_evaluated_root_actions_on_fibre
    {S W : Type*} [AddCommGroup S] [Module ℂ S] [AddCommGroup W] [Module ℂ W]
    (u k : ℂ) (Γ : planeLie →ₗ⁅ℂ⁆ Module.End ℂ S) (ε : S →ₗ[ℂ] W)
    (hp : ∀ Y : planeLie, Y.val 1 0 = 0 →
      ε.comp (Γ Y) = ((u + 1) * Y.val 0 0) • ε)
    (x : S) (hx : Γ planeH x = k • x) :
    ε (Γ planeE x) = ((u + k + 1) / 2) • ε x ∧
      ε (Γ planeF x) = ((u - k + 1) / 2) • ε x := by
  have hdual (ℓ : Module.Dual ℂ W) :=
    rankOne_evaluated_root_actions u k Γ (ℓ.comp ε)
      (fun Y hY ↦ by rw [LinearMap.comp_assoc, hp Y hY, LinearMap.comp_smul]) x hx
  have hsep (v w : W) (h : ∀ ℓ : Module.Dual ℂ W, ℓ v = ℓ w) : v = w := by
    by_contra hne
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr hne)
    rw [map_sub, h ℓ, sub_self] at hℓ
    exact zero_ne_one hℓ
  constructor
  · apply hsep
    intro ℓ
    rw [map_smul, smul_eq_mul]
    exact (hdual ℓ).1
  · apply hsep
    intro ℓ
    rw [map_smul, smul_eq_mul]
    exact (hdual ℓ).2

/-- Upper triangular evaluation with the normalized split character
determines the two root operators for the standard matrix realization of
the rank-one Lie algebra. -/
theorem rankOneCompact_actions_of_upper_triangular_evaluation
    {S : Type*} [AddCommGroup S] [Module ℂ S] (a : ℤ) (u : ℂ)
    (e : (ℤ →₀ ℂ) ≃ₗ[ℂ] S) (Γ : planeLie →ₗ⁅ℂ⁆ Module.End ℂ S)
    (ε : S →ₗ[ℂ] ℂ) (he : ∀ r, ε (e (rankOneCompactWeightVector r)) = 1)
    (hH : (Γ planeH).comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactCartan a))
    (hp : ∀ Y : planeLie, Y.val 1 0 = 0 →
      ε.comp (Γ Y) = ((u + 1) * Y.val 0 0) • ε) :
    (Γ planeE).comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactRaise a u) ∧
    (Γ planeF).comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactLower a u) := by
  apply rankOneCompact_actions_of_evaluation a u e (Γ planeE) (Γ planeF) (Γ planeH) ε he hH
  · simpa only [Γ.map_lie, map_smul, Ring.lie_def, Module.End.mul_eq_comp] using
      congrArg Γ (plane_sl2.lie_h_e_smul ℂ)
  · simpa only [Γ.map_lie, map_smul, map_neg, ← neg_smul, Ring.lie_def, Module.End.mul_eq_comp] using
      congrArg Γ (plane_sl2.lie_lie_smul_f ℂ)
  · have h := hp (planeE + planeF) (by
      change Complex.I / 2 + -Complex.I / 2 = 0
      ring)
    have hdiag : (planeE + planeF).val 0 0 = 1 := by
      change (1 : ℂ) / 2 + 1 / 2 = 1
      ring
    simpa only [hdiag, mul_one, map_add] using h
  · have h := hp (planeE - planeF - planeH) (by
      change Complex.I / 2 - (-Complex.I / 2) - Complex.I = 0
      ring)
    have hdiag : (planeE - planeF - planeH).val 0 0 = 0 := by
      change (1 : ℂ) / 2 - 1 / 2 - 0 = 0
      ring
    simpa only [hdiag, mul_zero, zero_smul, map_sub] using h

/-- A normalized Lie algebra intertwiner in the algebraic compact
realization is injective on the weights allowed at a two-line wall.
The even case also gives the bound for the rank-zero end wall. -/
theorem rankOneCompact_wall_injOn
    {S T : Type*} [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (a : ℤ) (ha : a = 0 ∨ a = 1) (u : ℂ)
    (h₀ : u + 1 ≠ 0) (h₁ : u ≠ 1) (hu : u ≠ 0)
    (e : (ℤ →₀ ℂ) ≃ₗ[ℂ] S) (f : (ℤ →₀ ℂ) ≃ₗ[ℂ] T)
    (Γ : planeLie →ₗ⁅ℂ⁆ Module.End ℂ S) (Γ' : planeLie →ₗ⁅ℂ⁆ Module.End ℂ T)
    (ε : S →ₗ[ℂ] ℂ) (ε' : T →ₗ[ℂ] ℂ)
    (he : ∀ r, ε (e (rankOneCompactWeightVector r)) = 1)
    (hf : ∀ r, ε' (f (rankOneCompactWeightVector r)) = 1)
    (hH : (Γ planeH).comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactCartan a))
    (hH' : (Γ' planeH).comp f.toLinearMap = f.toLinearMap.comp (rankOneCompactCartan a))
    (hp : ∀ Y : planeLie, Y.val 1 0 = 0 →
      ε.comp (Γ Y) = ((u + 1) * Y.val 0 0) • ε)
    (hp' : ∀ Y : planeLie, Y.val 1 0 = 0 →
      ε'.comp (Γ' Y) = ((-u + 1) * Y.val 0 0) • ε')
    (A : S →ₗ[ℂ] T) (hA : ∀ Y, A.comp (Γ Y) = (Γ' Y).comp A)
    (hnorm : A (e (rankOneCompactWeightVector 0)) = f (rankOneCompactWeightVector 0)) :
    let I := if a = 0 then ({-1, 0, 1} : Set ℤ) else {-1, 0}
    Set.InjOn A (e '' (Submodule.span ℂ (rankOneCompactWeightVector '' I) : Set (ℤ →₀ ℂ))) := by
  obtain ⟨hE, hF⟩ := rankOneCompact_actions_of_upper_triangular_evaluation a u e Γ ε he hH hp
  obtain ⟨hE', hF'⟩ :=
    rankOneCompact_actions_of_upper_triangular_evaluation a (-u) f Γ' ε' hf hH' hp'
  let B := f.symm.toLinearMap.comp (A.comp e.toLinearMap)
  have hB₀ : B (rankOneCompactWeightVector 0) = rankOneCompactWeightVector 0 := by
    change f.symm (A (e (rankOneCompactWeightVector 0))) = _
    rw [hnorm, LinearEquiv.symm_apply_apply]
  have transport (Y : planeLie) (P Q : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ))
      (hP : (Γ Y).comp e.toLinearMap = e.toLinearMap.comp P)
      (hQ : (Γ' Y).comp f.toLinearMap = f.toLinearMap.comp Q) :
      B.comp P = Q.comp B := by
    apply LinearMap.ext
    intro x
    apply f.injective
    have hPx := LinearMap.congr_fun hP x
    have hQx := LinearMap.congr_fun hQ (B x)
    have hAx := LinearMap.congr_fun (hA Y) (e x)
    change Γ Y (e x) = e (P x) at hPx
    change Γ' Y (f (B x)) = f (Q (B x)) at hQx
    change A (Γ Y (e x)) = Γ' Y (A (e x)) at hAx
    change f (B (P x)) = f (Q (B x))
    have hB (y : ℤ →₀ ℂ) : f (B y) = A (e y) := f.apply_symm_apply _
    rw [hB, ← hPx, hAx, ← hB, hQx]
  have hpull : ∀ U : Set (ℤ →₀ ℂ), Set.InjOn B U → Set.InjOn A (e '' U) := by
    intro U hinj v hv w hw heq
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨w, hw, rfl⟩ := hw
    exact congrArg e (hinj hv hw (congrArg f.symm heq))
  intro I
  apply hpull
  rcases ha with rfl | rfl
  · simpa [I] using rankOneCompact_even_injOn u h₀ h₁ B hB₀
      (transport planeE _ _ hE hE') (transport planeF _ _ hF hF')
  · simpa [I] using rankOneCompact_odd_injOn u hu B hB₀ (transport planeF _ _ hF hF')

end MatrixRealization

section HalfTrace

open Matrix

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- In compact coordinates the split Cartan element and the nilradical
generator satisfy $[H,N]=2N$. -/
theorem rankOneCompact_splitCartan_bracket :
    let H : Mat₂ := !![0,1;1,0]
    let N : Mat₂ := !![-1,1;-1,1]
    H * N - N * H = (2 : ℂ) • N := by
  intro H N
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H, N, Matrix.mul_apply, Fin.sum_univ_two]

/-- The adjoint endomorphism on the one-dimensional nilradical has
half-trace $u$, in the coordinate where it acts by $2u$. -/
theorem rankOneCompact_nilradical_halfTrace (u : ℂ) :
    (1 / 2 : ℂ) * LinearMap.trace ℂ ℂ ((2 * u) • LinearMap.id) = u := by
  rw [map_smul, LinearMap.trace_id]
  simp

end HalfTrace
end ClassicalFPP.SectionFour

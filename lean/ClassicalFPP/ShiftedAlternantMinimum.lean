import ClassicalFPP.ShiftedAlternantLeading
import ClassicalFPP.ShiftedAlternantSign

/-! The least total degree of a nonzero solution of the reflection equations. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2100

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "Poly" => MvPolynomial I ℂ

/-- The end equation is imposed in the signed case. In the unsigned
case only the adjacent equations are imposed. -/
structure Equations (b : Bool) (a c : ℂ) (F : Poly) : Prop where
  exchanges : Exchanges a F
  terminal : b = true → (C c + X (Fin.last n))*signChange (Fin.last n) F =
    (C c - X (Fin.last n))*F

/-- The least possible strictly decreasing sequence of nonnegative
exponents, subject to oddness in the signed case. -/
def staircase (n : ℕ) (b : Bool) : Fin (n+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦
    if b then 2*(n - i.val) + 1 else n - i.val

variable {a c : ℂ} {F : MvPolynomial (Fin (n+1)) ℂ} {b : Bool}

theorem Equations.odd (h : Equations true a c F) (i : I)
    {s : I →₀ ℕ} (hs : Leading F s) : Odd (s i) := by
  induction i using Fin.reverseInduction generalizing s with
  | last => exact odd_of_end (Fin.last n) (h.terminal rfl) hs.2.le hs.1
  | cast i ih =>
    have ho := ih (hs.transpose h.exchanges i)
    rw [transpose_apply,Equiv.swap_apply_right] at ho
    exact ho

theorem Equations.staircase_le (h : Equations b a c F)
    {s : I →₀ ℕ} (hs : Leading F s)
    (hd : ∀ i : Fin n, s i.succ < s i.castSucc) (j : I) :
    staircase n b j ≤ s j := by
  change (if b then 2*(n - j.val) + 1 else n - j.val) ≤ s j
  induction j using Fin.reverseInduction with
  | last =>
    cases b
    · simp
    obtain ⟨t,ht⟩ := h.odd (Fin.last n) hs
    simp only [Fin.val_last,↓reduceIte]
    omega
  | cast i ih =>
    have ht := hd i
    have hval : i.castSucc.val + 1 = i.succ.val := rfl
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte] at ih ⊢
      omega
    obtain ⟨u,hu⟩ := h.odd i.castSucc hs
    obtain ⟨v,hv⟩ := h.odd i.succ hs
    simp only [↓reduceIte] at ih ⊢
    omega

theorem Equations.staircase_le_degree (h : Equations b a c F) (hf : F ≠ 0) :
    size (staircase n b) ≤ F.totalDegree := by
  obtain ⟨s,hs,hd⟩ := decreasing_leading h.exchanges hf
  rw [hs.2,size_eq_sum,size_eq_sum]
  exact Finset.sum_le_sum (fun j _ ↦ h.staircase_le hs hd j)

/-- At the least possible degree every nonzero solution has nonzero
coefficient at the staircase monomial. -/
theorem Equations.staircase_coeff (h : Equations b a c F)
    (hdeg : F.totalDegree ≤ size (staircase n b)) (hf : F ≠ 0) :
    coeff (staircase n b) F ≠ 0 := by
  obtain ⟨s,hs,hd⟩ := decreasing_leading h.exchanges hf
  have he : size (staircase n b) = size s :=
    ((h.staircase_le_degree hf).antisymm hdeg).trans hs.2
  rw [size_eq_sum,size_eq_sum] at he
  have ht : staircase n b = s := by
    ext j
    exact (Finset.sum_eq_sum_iff_of_le
      (fun k _ ↦ h.staircase_le hs hd k)).mp he j (Finset.mem_univ _)
  rw [ht]
  exact hs.1

end ClassicalFPP.ShiftedAlternant

import ClassicalFPP.ShiftedAlternantDegree

/-! The lexicographically largest exponents of a shifted alternant. -/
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

/-- The adjacent reflection equations, with common shift $a$. -/
def Exchanges (a : ℂ) (F : Poly) : Prop :=
  ∀ i : Fin n, (C a + (X i.castSucc - X i.succ)) *
    rename (Equiv.swap i.castSucc i.succ) F =
    (C a - (X i.castSucc - X i.succ))*F

/-- A monomial of maximal total degree with nonzero coefficient. -/
def Leading (F : Poly) (s : I →₀ ℕ) : Prop :=
  coeff s F ≠ 0 ∧ F.totalDegree = size s

def transposeExponents (i : Fin n) (s : I →₀ ℕ) : I →₀ ℕ :=
  s.mapDomain (Equiv.swap i.castSucc i.succ)

theorem transpose_apply (i : Fin n) (s : I →₀ ℕ) (k : I) :
    transposeExponents i s k = s (Equiv.swap i.castSucc i.succ k) := by
  simp [transposeExponents]

theorem size_transpose (i : Fin n) (s : I →₀ ℕ) :
    size (transposeExponents i s) = size s := by
  simp only [size_eq_sum,transpose_apply]
  exact Equiv.sum_comp (Equiv.swap i.castSucc i.succ) s

variable {a : ℂ} {F : MvPolynomial (Fin (n+1)) ℂ} {s : Fin (n+1) →₀ ℕ}

theorem Leading.exchange (hs : Leading F s) (h : Exchanges a F) (i : Fin n) :
    coeff s F + coeff (transposeExponents i s) F = 0 := by
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have ht := top_add_eq_zero a (degree_difference hne) (h i) (transposeExponents i s)
    (by rw [size_transpose,hs.2])
  unfold transposeExponents at ht ⊢
  rw [coeff_rename_mapDomain _ (Equiv.swap i.castSucc i.succ).injective] at ht
  exact ht

theorem Leading.transpose (hs : Leading F s) (h : Exchanges a F) (i : Fin n) :
    Leading F (transposeExponents i s) := by
  refine ⟨fun he ↦ hs.1 ?_,by rw [size_transpose,hs.2]⟩
  simpa only [he,add_zero] using hs.exchange h i

theorem Leading.ne (hs : Leading F s) (h : Exchanges a F) (i : Fin n) :
    s i.castSucc ≠ s i.succ := by
  intro he
  have ht : transposeExponents i s = s := by
    ext k
    rw [transpose_apply]
    by_cases hl : k = i.castSucc
    · rw [hl,Equiv.swap_apply_left,he]
    by_cases hr : k = i.succ
    · rw [hr,Equiv.swap_apply_right,he]
    rw [Equiv.swap_apply_of_ne_of_ne hl hr]
  have hb := hs.exchange h i
  rw [ht,← two_mul] at hb
  exact (mul_ne_zero (by norm_num) hs.1) hb

private def weight (s : I →₀ ℕ) : ℕ := ∑ k, k.val * s k

private theorem weight_transpose (i : Fin n) (s : I →₀ ℕ) :
    weight (transposeExponents i s) + s i.succ = weight s + s i.castSucc := by
  let e := Equiv.swap i.castSucc i.succ
  have hw : weight (transposeExponents i s) = ∑ k, (e k).val * s k := by
    unfold weight
    rw [← Equiv.sum_comp e (fun k ↦ k.val * transposeExponents i s k)]
    simp [transpose_apply,e]
  rw [hw,weight]
  have he (k : I) : (e k).val * s k + (if k = i.succ then s i.succ else 0) =
      k.val * s k + (if k = i.castSucc then s i.castSucc else 0) := by
    have hn : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
    by_cases hl : k = i.castSucc
    · simp [hl,e,hn,add_mul]
    by_cases hr : k = i.succ
    · simp [hr,e,hn.symm,add_mul]
    simp [hl,hr,e,Equiv.swap_apply_of_ne_of_ne hl hr]
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    using Finset.sum_congr (show Finset.univ = (Finset.univ : Finset I) from rfl) (fun k _ ↦ he k)

/-- Every nonzero solution has a leading term whose exponents decrease
strictly from left to right. -/
theorem decreasing_leading (h : Exchanges a F) (hn : F ≠ 0) :
    ∃ s, Leading F s ∧ ∀ i : Fin n, s i.succ < s i.castSucc := by
  let T := F.support.filter fun t ↦ F.totalDegree = size t
  obtain ⟨u,hu,he⟩ := Finset.exists_mem_eq_sup F.support
    (MvPolynomial.support_nonempty.mpr hn) size
  have ht : T.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,he⟩⟩
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image T weight ht
  obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hs
  have hl : Leading F s := ⟨mem_support_iff.mp hm,hd⟩
  refine ⟨s,hl,fun i ↦ ?_⟩
  have hk := hl.transpose h i
  have hm' := hmin _ (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hk.1,hk.2⟩)
  have hw := weight_transpose i s
  have hne := hl.ne h i
  omega

end ClassicalFPP.ShiftedAlternant

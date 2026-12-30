import ClassicalFPP.SphericalActiveFixedTraces

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable [Nonempty T]

theorem direction_diagonal_zero {i : Fin n} {j : I} (h : j ≠ i.castSucc) (k : j ≠ i.succ) :
    diagonal (direction T i) j = 0 := by
  change (∑ t : T, direction T i (j,t) (j,t)) / _ = 0
  simp [direction,axis,h,k]

theorem axis_direction_commute (i : Fin n) (j : I) :
    ⁅axis T j,direction T i⁆ = 0 := by
  ext a b
  rw [axis_bracket]
  by_cases he : a = b
  · subst b; simp
  · simp [direction,axis,Matrix.diagonal_apply,he]

/-- Every exterior diagonal block is zero if it is scalar and its
normalized trace vanishes. -/
theorem diagonal_block_zero (X : Full) (j : I) (ht : diagonal X j = 0)
    (hs : ∃ c : ℂ, ∀ t u, X (j,t) (j,u) = c * if t = u then 1 else 0) :
    ∀ t u, X (j,t) (j,u) = 0 := by
  obtain ⟨c,hc⟩ := hs
  have hn : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (∑ t : T, X (j,t) (j,t)) / (Fintype.card T : ℂ) = 0 at ht
  simp only [hc,if_true,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    div_eq_zero_iff,hn,or_false,mul_eq_zero,false_or] at ht
  intro t u
  rw [hc,ht,zero_mul]

/-- A Lie algebra automorphism preserving the spectator projections
cannot move the grading vector out of its two active blocks if the
diagonal blocks of the image are scalar. -/
theorem orbit_support (i : Fin n) (e : (Full) ≃ₗ⁅ℂ⁆ (Full)) (h1 : e 1 = 1)
    (h : ∀ j, j ≠ i.castSucc → j ≠ i.succ → e (axis T j) = axis T j)
    (hs : ∀ j, j ≠ i.castSucc → j ≠ i.succ → ∃ c : ℂ, ∀ t u,
       e (direction T i) (j,t) (j,u) = c * if t = u then 1 else 0) :
    Supported i (e (direction T i)) := by
  let X := e (direction T i)
  have hz (j : I) (hj : j ≠ i.castSucc) (hk : j ≠ i.succ) :
      ∀ t u, X (j,t) (j,u) = 0 :=
    diagonal_block_zero X j ((fixed_diagonal e h1 _ (h _ hj hk) _).trans
      (direction_diagonal_zero hj hk)) (hs _ hj hk)
  have hb (j : I) (hj : j ≠ i.castSucc) (hk : j ≠ i.succ) :
      ⁅axis T j,X⁆ = 0 := by
    have he := congrArg e (axis_direction_commute (T := T) i j)
    rw [e.map_lie,h _ hj hk,map_zero] at he
    exact he
  rintro ⟨a,t⟩ ⟨b,u⟩ hn
  have he (j : I) (hj : j ≠ i.castSucc) (hk : j ≠ i.succ) :
      (if a = j then (1 : ℂ) else 0) = (if b = j then 1 else 0) := by
    have hf := axis_bracket j X (a,t) (b,u)
    rw [hb j hj hk,Matrix.zero_apply] at hf
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_right hn)
  constructor
  · by_cases ha : a = i.castSucc
    · exact ⟨.inl t,Prod.ext ha.symm rfl⟩
    by_cases ha' : a = i.succ
    · exact ⟨.inr t,Prod.ext ha'.symm rfl⟩
    have heq : b = a := by
      by_contra hba
      simpa [hba] using he a ha ha'
    subst b
    exact (hn (hz a ha ha' t u)).elim
  · by_cases hb : b = i.castSucc
    · exact ⟨.inl u,Prod.ext hb.symm rfl⟩
    by_cases hb' : b = i.succ
    · exact ⟨.inr u,Prod.ext hb'.symm rfl⟩
    have heq : a = b := by
      by_contra hab
      simpa [hab] using he b hb hb'
    subst a
    exact (hn (hz b hb hb' t u)).elim

end ClassicalFPP.SectionNine.ActiveBlock

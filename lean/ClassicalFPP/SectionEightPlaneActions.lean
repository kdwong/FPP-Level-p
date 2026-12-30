import ClassicalFPP.SectionEightPlaneRestriction

/-! The elementary identities follow from a single Lie action on the
inducing character and the unchanged area forms. -/
noncomputable section
namespace ClassicalFPP.SectionEight
open SectionNine Signed PlaneOperators
set_option autoImplicit false
set_option maxHeartbeats 670000
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "l" => Fin.last n

/-- The coefficient at the $j$-th plane includes two for every plane
to its right. The constant $c$ includes the final line and the twist. -/
def planeCoefficients (c : ℝ) (x : I → ℝ) (j : I) : ℝ :=
  x j + 2 * ((n:ℝ) - j.val) + c

theorem planeCoefficients_last (c : ℝ) (x : I → ℝ) :
    planeCoefficients c x l = x l + c := by simp [planeCoefficients]

theorem planeCoefficients_sub (c : ℝ) (x : I → ℝ) (i : Fin n) :
    planeCoefficients c x i.castSucc - planeCoefficients c x i.succ =
      2 + (x i.castSucc - x i.succ) := by
  simp only [planeCoefficients,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (F G : (Fin (n+1) → ℝ) →ₗ[ℝ] V) (c : ℝ) (x : Fin (n+1) → ℝ)

/-- Subtracting the common component fixed by the exchange gives the
factor $(2-u)/(2+u)$ without any division. -/
theorem exchange_of_action (i : Fin n)
    (hs : ∀ f : I → ℝ, f i.castSucc = f i.succ → F f = G f)
    (ha : F (planeCoefficients c (x ∘ adjacent i)) = G (planeCoefficients c x)) :
    let u := x i.succ - x i.castSucc
    let d := plane i.castSucc - plane i.succ
    F ((4 + 2*u) • d) = G ((4 - 2*u) • d) := by
  intro u d
  let a := planeCoefficients c (x ∘ adjacent i)
  let b := planeCoefficients c x
  have hj : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have hd : a i.castSucc - a i.succ = 2 + u := by
    rw [planeCoefficients_sub]
    simp [u,adjacent]
  have hf : ((4:ℝ) • a - (4 + 2*u) • d) i.castSucc = ((4:ℝ) • a - (4 + 2*u) • d) i.succ := by
    simp only [Pi.sub_apply,Pi.smul_apply,d,plane,if_true,if_neg hj,if_neg hj.symm,
      smul_eq_mul]
    linarith
  have he : (4:ℝ) • a - (4 + 2*u) • d = (4:ℝ) • b - (4 - 2*u) • d := by
    funext j
    by_cases h : j = i.castSucc
    · subst j
      simp [a,b,d,u,planeCoefficients,plane,adjacent,hj]
      <;> ring
    by_cases h' : j = i.succ
    · subst j
      simp [a,b,d,u,planeCoefficients,plane,adjacent,hj.symm]
      <;> ring
    simp [a,b,d,planeCoefficients,plane,adjacent,h,h',Equiv.swap_apply_of_ne_of_ne]
  have ht : F ((4:ℝ) • a - (4 + 2*u) • d) = G ((4:ℝ) • b - (4 - 2*u) • d) := by
    rw [← he]
    exact hs _ hf
  have h : F a = G b := ha
  rw [map_sub,map_sub,map_smul F (4:ℝ) a,map_smul G (4:ℝ) b,h] at ht
  exact sub_right_inj.mp ht

/-- The same subtraction at the last plane yields the two coefficients
$c+x$ and $c-x$, including when both vanish. -/
theorem end_of_action
    (hs : ∀ f : I → ℝ, f l = 0 → F f = G f)
    (ha : F (planeCoefficients c (lastChange x)) = G (planeCoefficients c x)) :
    F ((c + -x l) • plane l) = G ((c - -x l) • plane l) := by
  let a := planeCoefficients c (lastChange x)
  let b := planeCoefficients c x
  have hf : (a - (c + -x l) • plane l) l = 0 := by
    simp [a,planeCoefficients_last,lastChange,plane,add_comm]
  have he : a - (c + -x l) • plane l = b - (c - -x l) • plane l := by
    funext j
    by_cases hj : j = l
    · subst j
      simp [a,b,planeCoefficients_last,lastChange,plane,add_comm]
    simp [a,b,planeCoefficients,lastChange,plane,hj]
  have ht : F (a - (c + -x l) • plane l) = G (b - (c - -x l) • plane l) := by
    rw [← he]
    exact hs _ hf
  have h : F a = G b := ha
  rw [map_sub,map_sub,h] at ht
  exact sub_right_inj.mp ht

end ClassicalFPP.SectionEight

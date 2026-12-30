import AlgebraicFPP.SpinPlaneParameters

/-! Uniqueness of the degree and exponent pairs at the mixed spin cut. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 670000

namespace ClassicalFPP.SectionSeven.Parameters

variable {a b : ℕ} {α : Weight a} {β : Weight b} {C : Cut α β}
  {v : FullIndex a b 0 1 → ℝ} {x y : Fin (rank α β) → ℝ}

local notation "c" => contents α β 0 1
local notation "ι" => {i // Retained α β i}
local notation "m" => multiplicity α β

/-- Absolute differences count each plane twice, independently of the
order of the two endpoints. The fixed string is counted once. -/
theorem absolute_sum (P : Parameters C v x) (F : ℝ → ℝ → ℕ) :
    (∑ j : (ι), F ((c) j.val) |v j.val - (c) j.val|) =
      2 * (∑ i, F (centre (C.degree i)) (x i)) +
        ∑ j : Fin (m), F (j.val + (1 : ℝ)) 0 := by
  obtain ⟨e,he⟩ := P.coordinates
  let g (z : ℝ × ℝ) := F z.1 |z.2 - z.1|
  change (∑ j : (ι), g ((c) j.val, v j.val)) = _
  rw [← Equiv.sum_comp e (fun j ↦ g ((c) j.val,v j.val)), two_mul]
  have sub (s t : ℝ) : s - t - s = -t := by abel
  have habs (i) : |x i| = x i := abs_of_nonneg (P.nonneg i)
  simp only [he,PlaneIndex,Fintype.sum_sum_type,planeParameter,Sum.elim_inl,Sum.elim_inr,
    g, add_sub_cancel_left, sub, abs_neg, habs, sub_self, abs_zero]

/-- Two nonnegative lists describe the same fine parameter exactly when
they are related by a permutation preserving every plane degree. -/
theorem permute_iff (P : Parameters C v x) :
    Parameters C v y ↔ ∃ π : Equiv.Perm (Fin (rank α β)),
      (∀ i, C.degree (π i) = C.degree i) ∧ y = x ∘ π := by
  constructor
  · intro Q
    have h (F : ℝ × ℝ → ℕ) :
        (∑ i, F (centre (C.degree i),y i)) = ∑ i, F (centre (C.degree i),x i) := by
      let g (s t : ℝ) := F (s,t)
      have he := (Q.absolute_sum g).symm.trans (P.absolute_sum g)
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel he)
    obtain ⟨π,hπ⟩ := equiv_of_equal_sums (fun i ↦ (centre (C.degree i),y i))
      (fun i ↦ (centre (C.degree i),x i)) h
    refine ⟨π,fun i ↦ ?_,funext fun i ↦ (Prod.mk.inj (hπ i)).2.symm⟩
    have he := (Prod.mk.inj (hπ i)).1
    unfold centre at he
    exact Nat.cast_injective (R := ℝ) (by linarith)
  rintro ⟨π,hπ,rfl⟩
  exact P.permute π hπ

end ClassicalFPP.SectionSeven.Parameters

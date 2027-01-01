import SharedGK.Modules.Basic
import AlgebraicFPP.QuaternionicCartanLabels

/-! The change from a limit parameter to a discrete inducing datum
at zero, in the convention of Li–Paul–Tan–Zhu, (2.9) and (2.11). -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 380000
namespace ClassicalFPP.SectionFive.CartanData

/-- For a multiset of positive integral contents removed from both rows,
agreement on either compact row forces the supplementary labels to be
twice those contents, with the same multiplicities. -/
theorem doubled_at_zero {u : Multiset ℝ} {a μ : Multiset ℕ}
    (h : u + a.map (fun x : ℕ ↦ (x : ℝ)) = u + μ.map (fun x : ℕ ↦ (x : ℝ) / 2)) :
    μ = a.map (fun x ↦ 2 * x) := by
  have hi : Function.Injective (fun x : ℕ ↦ (x : ℝ) / 2) := by
    intro x y he
    exact_mod_cast (show (x : ℝ) = (y : ℝ) by linarith)
  apply Multiset.map_injective hi
  rw [← add_left_cancel h,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x _
  simp

/-- The two occurrences at the same positive content, one on each row,
become one discrete inducing line with zero real character. -/
theorem replace_equal_entries (u v : Multiset ℝ) (a : Multiset ℕ)
    (p : Multiset (ℝ × ℝ)) :
    let w := a.map (fun x : ℕ ↦ (x : ℝ))
    let q := a.map (fun x ↦ (((2*x : ℕ) : ℝ)/2, (0 : ℝ)))
    ((u+w)+(v+w)).map (fun y ↦ (y,(0 : ℝ))) + p + p.map (fun z ↦ (z.1,-z.2)) =
      (u+v).map (fun y ↦ (y,(0 : ℝ))) + (p+q) +
        (p+q).map (fun z ↦ (z.1,-z.2)) := by
  simp only [Multiset.map_add,Multiset.map_map,Function.comp_def,neg_zero,Nat.cast_mul,
    Nat.cast_ofNat,mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))]
  ac_rfl

/-- The final-parameter condition F-2 fails on every added line. -/
theorem supplementary_not_final {a μ : Multiset ℕ} {u : Multiset ℝ}
    (h : u + a.map (fun x : ℕ ↦ (x : ℝ)) = u + μ.map (fun x : ℕ ↦ (x : ℝ) / 2))
    (k : ℕ) (hk : k ∈ μ) : ¬ Odd k := by
  rw [doubled_at_zero h] at hk
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hk
  rintro ⟨t,ht⟩
  omega

#print axioms doubled_at_zero
#print axioms replace_equal_entries
#print axioms supplementary_not_final
end ClassicalFPP.SectionFive.CartanData

import ClassicalFPP.SectionFourCentralHalfRootSignProduct

/-! Evaluation of a type-C root on coordinate signs. -/

noncomputable section
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFour

private theorem integerRootSignValue_two_single {n : ℕ}
    (eps : Fin n → ℂ) (hsquare : ∀ i, eps i ^ 2 = 1)
    (i j : Fin n) (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    integerRootSignValue eps (Pi.single i a + Pi.single j b) = eps i * eps j := by
  by_cases hij : i = j
  · subst j
    have hfalse (k : Fin n) :
        |((Pi.single i a + Pi.single i b : Fin n → ℤ) k)| ≠ 1 := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        by_cases hik : i = k <;> simp [Pi.single_apply, hik]
    have he : integerRootSignValue eps (Pi.single i a + Pi.single i b) = 1 := by
      unfold integerRootSignValue
      apply Finset.prod_eq_one
      intro k _
      rw [if_neg (hfalse k)]
    rw [he]
    simpa only [pow_two] using (hsquare i).symm
  · have habs (k : Fin n) :
        |((Pi.single i a + Pi.single j b : Fin n → ℤ) k)| = 1 ↔ k = i ∨ k = j := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        by_cases hik : i = k <;> by_cases hjk : j = k <;>
          simp_all [Pi.single_apply] <;> aesop
    have hset : Finset.univ.filter (fun k : Fin n ↦ k = i ∨ k = j) = {i, j} := by
      ext k
      simp
    unfold integerRootSignValue
    simp_rw [habs]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, mul_one]
    rw [hset, Finset.prod_pair hij]

/-- The sign attached to a signed coordinate difference is the product
of the two coordinate signs. Long roots have value one. -/
theorem integerRootSignValue_symplecticRoot {n : ℕ}
    (eps : Fin n → ℂ) (hsquare : ∀ i, eps i ^ 2 = 1)
    (p q : Fin n ⊕ Fin n) :
    integerRootSignValue eps (integerSymplecticRoot p q) =
      eps (Sum.elim id id p) * eps (Sum.elim id id q) := by
  apply integerRootSignValue_two_single eps hsquare
    (Sum.elim id id p) (Sum.elim id id q)
    (Sum.elim (fun _ ↦ (1 : ℤ)) (fun _ ↦ -1) p)
    (-Sum.elim (fun _ ↦ (1 : ℤ)) (fun _ ↦ -1) q)
  · cases p <;> simp
  · cases q <;> simp

end ClassicalFPP.SectionFour

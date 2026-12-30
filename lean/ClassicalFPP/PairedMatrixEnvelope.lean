import ClassicalFPP.PairedMatrixProducts

/-! The defining associative algebra and the support of orthogonal summands. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
namespace ClassicalFPP.CompactFactor
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : Type} [Fintype J] [DecidableEq J]
  (o : J → J) (ho : Function.Involutive o)
local notation "R" => orthogonalPairingRootVector o ho
local notation "E" i:arg j:arg => (Matrix.single i j (1 : ℂ) : Matrix J J ℂ)

/-- The full matrix units of the defining space are products of
skew-adjoint matrices. The involution may have fixed points. -/
theorem single_mem_of_paired (hc : 2 < Fintype.card J)
    (T : Subalgebra ℂ (Matrix J J ℂ)) (hT : ∀ i j, (R i j).val ∈ T)
    (i j : J) : E i j ∈ T := by
  have hx (a b : J) (h : a ≠ b) : E a b ∈ T := by
    have hh : ({o a,o b} : Finset J).card < (Finset.univ : Finset J).card :=
      Finset.card_le_two.trans_lt (by rwa [Finset.card_univ])
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    have h₁ : o a ≠ o b := ho.injective.ne h
    have he : (R a k).val * (R k b).val = E a b := by
      change (E a k - E (o k) (o a)) * (E k b - E (o b) (o k)) = _
      simp [Matrix.sub_mul,Matrix.mul_sub,Ne.symm hk.1,hk.2,h₁]
    rw [← he]
    exact T.mul_mem (hT _ _) (hT _ _)
  by_cases h : i = j
  · subst j
    haveI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨k,hk⟩ := exists_ne i
    simpa using T.mul_mem (hx i k hk.symm) (hx k i hk)
  exact hx _ _ h

/-- Both indices of each nonzero entry belong to the given summand. -/
def Supported (s : Set J) (M : Matrix J J ℂ) : Prop :=
  ∀ i j, M i j ≠ 0 → i ∈ s ∧ j ∈ s

theorem Supported.commutes_single {s : Set J} {M : Matrix J J ℂ}
    (h : Supported s M) {i j : J} (hi : i ∉ s) (hj : j ∉ s) :
    Commute M (E i j) := by
  have hc (a : J) : M a i = 0 := by
    by_contra hn
    exact hi (h a i hn).2
  have hr (b : J) : M j b = 0 := by
    by_contra hn
    exact hj (h j b hn).1
  change M * E i j = E i j * M
  ext a b
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha,hb,hc,hr]

/-- Skew adjointness excludes the scalar action on the complementary
summand, even when this summand consists of one isotropic pair. -/
theorem supported_of_commutes {s : Set J} (hs : ∀ i, o i ∈ s ↔ i ∈ s)
    {M : Matrix J J ℂ} (hm : ∀ i j, M i j = -M (o j) (o i))
    (h : ∀ i j, i ∉ s → j ∉ s → Commute M (E i j)) : Supported s M := by
  have hr (i : J) (hi : i ∉ s) (j : J) : M i j = 0 := by
    by_cases hj : j = i
    · subst j
      have he := congrArg (fun X : Matrix J J ℂ ↦ X i (o i))
        (h i (o i) hi (mt (hs i).mp hi)).eq
      simp only [Matrix.mul_single_apply_same,Matrix.single_mul_apply_same,mul_one,one_mul] at he
      have ht := hm i i
      rw [← he] at ht
      exact (mul_eq_zero.mp (show (2:ℂ) * M i i = 0 by
        rw [two_mul,← eq_neg_iff_add_eq_zero]; exact ht)).resolve_left (by norm_num)
    have he := congrArg (fun X : Matrix J J ℂ ↦ X i j) (h i i hi hi).eq
    simpa [hj] using he.symm
  intro i j hne
  refine ⟨Classical.byContradiction fun hi ↦ hne (hr i hi j),?_⟩
  by_contra hj
  exact hne ((hm i j).trans (by rw [hr (o j) (mt (hs j).mp hj),neg_zero]))

end ClassicalFPP.CompactFactor

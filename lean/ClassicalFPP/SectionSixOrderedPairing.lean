import SharedGK.Modules.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Order.Preorder.Finite

/-! Order-preserving identification of finite paired orthogonal coordinates. -/

noncomputable section

namespace ClassicalFPP.SectionSix

theorem pairedHeight_involutive {A : Type*} (σ : A → A) (h : A → ℝ)
    (hh : ∀ a, h (σ a) = -h a) (hinj : Function.Injective h) :
    Function.Involutive σ := by
  intro a
  apply hinj
  rw [hh, hh, neg_neg]

/-- Equal cardinality and regular antisymmetric heights determine an
order-preserving coordinate equivalence that also preserves the pairing. -/
theorem exists_ordered_paired_equiv
    {A B : Type*} [Fintype A] [Fintype B]
    (σ : A → A) (τ : B → B) (h : A → ℝ) (k : B → ℝ)
    (hh : ∀ a, h (σ a) = -h a) (hk : ∀ b, k (τ b) = -k b)
    (hinj : Function.Injective h) (kinj : Function.Injective k)
    (hcard : Fintype.card A = Fintype.card B) :
    ∃ f : A ≃ B, (∀ a, f (σ a) = τ (f a)) ∧
      ∀ a b, h a < h b ↔ k (f a) < k (f b) := by
  letI : LinearOrder A := LinearOrder.lift' h hinj
  letI : LinearOrder B := LinearOrder.lift' k kinj
  let f : A ≃o B := (Fintype.orderIsoFinOfCardEq A rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq B hcard.symm)
  have hσ : StrictAnti σ := by
    intro a b hab
    change h (σ b) < h (σ a)
    rw [hh, hh]
    exact neg_lt_neg hab
  have hτ : StrictAnti τ := by
    intro a b hab
    change k (τ b) < k (τ a)
    rw [hk, hk]
    exact neg_lt_neg hab
  let q : A → A := fun a ↦ f.symm (τ (f (σ a)))
  have hq : StrictMono q := by
    intro a b hab
    exact f.symm.strictMono (hτ (f.strictMono (hσ hab)))
  refine ⟨f.toEquiv, ?_, ?_⟩
  · intro a
    change f (σ a) = τ (f a)
    have he : τ (f (σ a)) = f a := by
      simpa only [q, f.apply_symm_apply] using congrArg f (hq.apply_eq (x := a))
    simpa only [pairedHeight_involutive τ k hk kinj (f (σ a))] using congrArg τ he
  · intro a b
    change a < b ↔ f a < f b
    exact f.lt_iff_lt.symm

end ClassicalFPP.SectionSix

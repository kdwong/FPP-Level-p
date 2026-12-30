import AlgebraicFPP.UnitarySection
import Mathlib.Data.Fintype.EquivFin

/-! Construction of the maximal matching for a unitary group. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySection
open ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : I → Bool}
local notation "M" => Matrix I I ℂ

/-- Pair every coordinate in the smaller row with a distinct
coordinate in the larger one. The smaller row may be empty. -/
theorem exists_frame (s : I → Bool) : ∃ n : ℕ, Nonempty (Frame s (Fin n)) := by
  let F (b : Bool) := {i : I // s i = b}
  letI (b : Bool) : Fintype (F b) := inferInstanceAs (Fintype {i : I // s i = b})
  have h : ∃ b, Fintype.card (F b) ≤ Fintype.card (F (!b)) := by
    rcases le_total (Fintype.card (F false)) (Fintype.card (F true)) with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨b,hb⟩ := h
  let n := Fintype.card (F b)
  let e : Fin n ≃ F b := (Fintype.equivFin (F b)).symm
  obtain ⟨t⟩ : Nonempty (F b ↪ F (!b)) := Function.Embedding.nonempty_of_card_le hb
  let u (a : Fin n × Bool) : I := if a.2 = b then (e a.1).val else (t (e a.1)).val
  have hu (a : Fin n × Bool) : s (u a) = a.2 := by
    dsimp only [u]
    split_ifs with he
    · exact (e a.1).property.trans he.symm
    have hd : (!b) = a.2 :=
      (show ∀ x y : Bool, x ≠ y → (!y) = x by decide) _ _ he
    exact (t (e a.1)).property.trans hd
  have hi : Function.Injective u := by
    rintro ⟨i,r⟩ ⟨j,l⟩ h
    have he : r = l := (hu (i,r)).symm.trans ((congrArg s h).trans (hu (j,l)))
    subst l
    refine Prod.ext ?_ rfl
    by_cases hr : r = b
    · simp only [u,if_pos hr] at h
      exact e.injective (Subtype.ext h)
    simp only [u,if_neg hr] at h
    exact e.injective (t.injective (Subtype.ext h))
  refine ⟨n,⟨⟨⟨u,hi⟩,hu,?_⟩⟩⟩
  have cover (i : I) (hi : s i = b) : i ∈ Set.range u := by
    obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
    exact ⟨(k,b),by simp [u,hk]⟩
  intro i j hne
  have h : s i = b ∨ s j = b :=
    (show ∀ x y z : Bool, x ≠ y → x = z ∨ y = z by decide) _ _ _ hne
  exact h.imp (cover i) (cover j)

end UnitarySection

end ClassicalFPP

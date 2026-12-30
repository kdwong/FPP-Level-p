import AlgebraicFPP.Symplectic.QuaternionicLowerSites
import AlgebraicFPP.Symplectic.RowDeviation
import ClassicalFPP.SectionFiveQuaternionicContentGrading

/-! The character of a general linear block has the same centre
before and after restriction to a lower set of contents. -/

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ClassicalFPP.SectionFive

namespace LowerAxes
open SymplecticSum

private theorem count_restrict {I J : Type} [Fintype I] [Fintype J]
    {e : J → I} (he : Function.Injective e) (P : I → Prop) [DecidablePred P]
    (hp : ∀ i, P i → i ∈ Set.range e) :
    (Finset.univ.filter fun j ↦ P (e j)).card = (Finset.univ.filter P).card := by
  refine Finset.card_bij (fun j _ ↦ e j) ?_ (fun _ _ _ _ heq ↦ he heq) ?_
  · exact fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
  intro i hi
  obtain ⟨j,rfl⟩ := hp i (Finset.mem_filter.mp hi).2
  exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩,rfl⟩

theorem lower_equal {I J : Type} [Fintype I] [Fintype J]
    {e : J → I} {c : I → ℝ} {S : Set ℝ} (he : Function.Injective e)
    (hS : IsLowerSet S) (heq : ∀ i, c i ∈ S ↔ i ∈ Set.range e) (j : J) :
    lower (c ∘ e) (c (e j)) = lower c (c (e j)) ∧
    equal (c ∘ e) (c (e j)) = equal c (c (e j)) := by
  have hm : c (e j) ∈ S := (heq _).mpr ⟨j,rfl⟩
  exact ⟨count_restrict he (fun i ↦ c i < c (e j))
      (fun i h ↦ (heq _).mp (hS h.le hm)),
    count_restrict he (fun i ↦ c i = c (e j))
      (fun i h ↦ (heq _).mp (hS h.le hm))⟩

variable {p q r t : ℕ} {α : Weight p} {β : Weight q} {γ : Weight r} {η : Weight t}
    {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q} {S : Set ℝ}

theorem centre_counts (α : Weight p) (β : Weight q) (x : ℝ) :
    Rows.centre α β x =
      x - (2 * (lower (quaternionicContentCoordinates α β) x : ℝ) +
        equal (quaternionicContentCoordinates α β) x + 1) / 2 := by
  rw [Rows.centre,lower_sum,equal_sum,Nat.cast_add,Nat.cast_add]
  have hb : (quaternionicContentCoordinates α β ∘ Sum.inr) = Rows.atRow β α := by
    funext i
    simp only [Function.comp_apply,quaternionicContentCoordinates,Sum.elim_inr,Rows.atRow,Rows.swap α β]
  rw [hb]
  rfl

theorem centre (he : Function.Injective e) (hS : IsLowerSet S)
    (heq : ∀ i, quaternionicContentCoordinates α β i ∈ S ↔ i ∈ Set.range e)
    (hc : quaternionicContentCoordinates γ η = quaternionicContentCoordinates α β ∘ e)
    (j : Fin r ⊕ Fin t) :
    Rows.centre γ η (quaternionicContentCoordinates γ η j) =
    Rows.centre α β (quaternionicContentCoordinates α β (e j)) := by
  obtain ⟨hl,hm⟩ := lower_equal he hS heq j
  rw [centre_counts,centre_counts,hc,Function.comp_apply,hl,hm]

/-- The content and the two compact weights restrict simultaneously. -/
theorem lowest_rows {b : Bool} (hα : Antitone α) (hβ : Antitone β)
    (he : RowAxes b e) (hS : IsLowerSet S)
    (hsel : ∀ i, quaternionicContentCoordinates α β i ∈ S ↔ i ∈ Set.range e) :
    ∃ (γ : Weight r) (η : Weight t), Antitone γ ∧ Antitone η ∧
      (∀ i, Sum.elim γ η i = Sum.elim α β (e i)) ∧
      quaternionicContentCoordinates γ η = quaternionicContentCoordinates α β ∘ e := by
  obtain ⟨u,v,hu,hv,h₁,_,h₂⟩ := restrict_weights hα hβ he hS hsel
  exact ⟨u,v,hu,hv,h₁,funext h₂⟩

end LowerAxes
end ClassicalFPP.SectionFive

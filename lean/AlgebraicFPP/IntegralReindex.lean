import ClassicalFPP.SectionSixMovingLines
import AlgebraicFPP.SymmetricPlanes

/-! Positive bounds and symmetry are unchanged when the two compact
rows are interchanged. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionSix
open IntegralDatum

variable {I J : Type*} {c v : I → ℝ} {c' v' : J → ℝ} (σ : I ≃ J)
  (hc : ∀ i, c' (σ i) = c i) (hv : ∀ i, v' (σ i) = v i)

include hc hv in
theorem SymmetricDifferences.reindex [Fintype I] [Fintype J]
    (h : SymmetricDifferences c (fun i ↦ v i - c i)) :
    SymmetricDifferences c' (fun j ↦ v' j - c' j) := by
  intro F hF
  rw [← Equiv.sum_comp σ (fun j ↦ F (c' j) (v' j - c' j)),
    ← Equiv.sum_comp σ (fun j ↦ F (c' j) (-(v' j - c' j)))]
  simp only [hc,hv]
  exact h F hF

include hc hv in
theorem IntegralDatum.PositiveEstimates.reindex {m : ℕ} (h : PositiveEstimates m c v) :
    PositiveEstimates m c' v' := by
  constructor
  · intro ℓ r gap j
    obtain ⟨i,rfl⟩ := σ.surjective j
    have hrange : Set.range (fun i ↦ |v i|) = Set.range (fun j ↦ |v' j|) := by
      ext u
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨σ a,congrArg abs (hv a)⟩
      rintro ⟨b,rfl⟩
      obtain ⟨a,rfl⟩ := σ.surjective b
      exact ⟨a,congrArg abs (hv a).symm⟩
    rw [hc,hv]
    exact h.ordinary ℓ r (hrange.symm ▸ gap) i
  · intro hm hw j
    obtain ⟨i,rfl⟩ := σ.surjective j
    rw [hc]
    exact h.half hm (fun k ↦ by rw [← hv]; exact hw _) i
  intro hpos hhalf j
  obtain ⟨i,rfl⟩ := σ.surjective j
  obtain ⟨n,e,⟨k,hk⟩,⟨l,hl⟩,hd⟩ := h.steps
    (fun a ↦ by rw [← hc]; exact hpos _)
    (fun hm a ↦ by rw [← hc]; exact hhalf hm _) i
  refine ⟨n,e.trans σ.toEmbedding,⟨k,congrArg σ hk⟩,⟨l,?_⟩,?_⟩
  · change 0 < v' (σ (e l))
    rwa [hv]
  intro t
  change |v' (σ (e t.succ)) - v' (σ (e t.castSucc))| ≤ 1
  rw [hv,hv]
  exact hd t

end ClassicalFPP.SectionSix

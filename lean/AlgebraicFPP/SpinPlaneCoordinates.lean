import AlgebraicFPP.SpinCutCenters

/-! The retained subset and the parameters of its real planes. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven

variable {a b : ℕ} {α : Weight a} {β : Weight b}

/-- Membership in the retained union of complete content blocks. -/
def Retained (α : Weight a) (β : Weight b) (i : FullIndex a b 0 1) : Prop :=
  ∃ B ∈ retainedSites β α 1 0, contents α β 0 1 i = content (diagram α β) 0 B

abbrev PlaneIndex (r m : ℕ) := (Fin r ⊕ Fin r) ⊕ Fin m

def planeParameter {r m : ℕ} (l : Fin r → ℕ) (x : Fin r → ℝ) :
    PlaneIndex r m → ℝ × ℝ :=
  Sum.elim (Sum.elim (fun i ↦ (centre (l i), centre (l i) + x i))
    (fun i ↦ (centre (l i), centre (l i) - x i)))
      (fun z ↦ (z.val + 1, z.val + 1))

/-- The parameter dictionary of SRV, Proposition 4.2 and Theorem 4.3,
in the original coordinates after the cancelling shifts. The equivalence
allows arbitrary order within a block and preserves multiplicities. -/
structure Parameters (C : Cut α β) (v : FullIndex a b 0 1 → ℝ)
    (x : Fin (rank α β) → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ x j
  coordinates : ∃ e : PlaneIndex (rank α β) (multiplicity α β) ≃ {i // Retained α β i},
    ∀ j, (contents α β 0 1 (e j), v (e j)) = planeParameter C.degree x j

namespace Parameters
variable {C : Cut α β} {v : FullIndex a b 0 1 → ℝ} {x : Fin (rank α β) → ℝ}
  (P : Parameters C v x)

include P in
theorem permute (e : Equiv.Perm (Fin (rank α β))) (hl : ∀ i, C.degree (e i) = C.degree i) :
    Parameters C v (x ∘ e) := by
  obtain ⟨f, hf⟩ := P.coordinates
  let σ := Equiv.sumCongr (Equiv.sumCongr e e) (Equiv.refl (Fin (multiplicity α β)))
  refine ⟨fun i ↦ P.nonneg _, σ.trans f, fun i ↦ ?_⟩
  rw [Equiv.trans_apply, hf]
  rcases i with (i | i) | i <;> simp [σ, planeParameter, hl]

end Parameters

end ClassicalFPP.SectionSeven

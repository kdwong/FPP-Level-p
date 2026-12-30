import AlgebraicFPP.Symplectic.FibreTransposition

/-! Inner conjugacy of all orders on an individual general linear factor. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PolarRestriction.Fibre
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type*} {w : I → ℝ} {u : J → ℝ}

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

theorem fixesCenter_refl (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    FixesCenter ((LieEquiv.refl : L ≃ₗ⁅ℂ⁆ L)) := by
  intro z
  change TauCeti.UniversalEnvelopingAlgebra.map ℂ (LieHom.id : L →ₗ⁅ℂ⁆ L) z.val = z.val
  rw [TauCeti.UniversalEnvelopingAlgebra.map_id] <;> rfl

namespace Realization
variable [Fintype I] [DecidableEq I] (D : Realization L w)

private def moved (σ : Equiv.Perm I) : Finset I := Finset.univ.filter fun i ↦ σ i ≠ i

private theorem moved_lt (σ : Equiv.Perm I) (i : I) (hi : σ i ≠ i) :
    (moved (σ.trans (Equiv.swap i (σ i)))).card < (moved σ).card := by
  apply Finset.card_lt_card
  refine ⟨?_,?_⟩
  · intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h ↦ ?_⟩
    apply (Finset.mem_filter.mp hk).2
    change Equiv.swap i (σ i) (σ k) = k
    have hk₁ : k ≠ i := by rintro rfl; exact hi h
    have hk₂ : k ≠ σ i := fun he ↦ hk₁ (σ.injective (h.trans he))
    rw [h,Equiv.swap_apply_of_ne_of_ne hk₁ hk₂]
  · intro h
    have hx := h (show i ∈ moved σ from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    exact (Finset.mem_filter.mp hx).2 (Equiv.swap_apply_right _ _)

/-- This permutation is induced by products of elementary unipotents
inside the separate blocks. Its action on the enveloping centre is trivial. -/
theorem permute (σ : Equiv.Perm I) (hσ : ∀ i, w (σ i) = w i) :
    ∃ e : L ≃ₗ⁅ℂ⁆ L, FixesCenter e ∧ ∀ (k : I) (x : L),
      D.matrix x = single k k 1 → D.matrix (e x) = single (σ k) (σ k) 1 := by
  induction hn : (moved σ).card using Nat.strong_induction_on generalizing σ with
  | h n ih =>
    by_cases h : ∀ i, σ i = i
    · refine ⟨(LieEquiv.refl : L ≃ₗ⁅ℂ⁆ L), fixesCenter_refl L,fun k x hx ↦ ?_⟩
      rw [h k]
      exact hx
    obtain ⟨i,hi⟩ := not_forall.mp h
    let τ := Equiv.swap i (σ i)
    have hτ (k : I) : w (τ k) = w k := by
      by_cases h₁ : k = i
      · subst k
        exact (congrArg w (Equiv.swap_apply_left _ _)).trans (hσ i)
      by_cases h₂ : k = σ i
      · subst k
        exact (congrArg w (Equiv.swap_apply_right _ _)).trans (hσ i).symm
      exact congrArg w (Equiv.swap_apply_of_ne_of_ne h₁ h₂)
    have lt : (moved (σ.trans τ)).card < n := hn ▸ moved_lt σ i hi
    have hm (k : I) : w ((σ.trans τ) k) = w k := (hτ (σ k)).trans (hσ k)
    obtain ⟨f,hf,h₁⟩ := ih _ lt (σ.trans τ) hm rfl
    obtain ⟨g,hg,h₂⟩ := D.transposition (Ne.symm hi) (hσ i).symm
    refine ⟨f.trans g, hf.trans hg, fun k x hx ↦ ?_⟩
    have he := h₂ _ _ (h₁ k x hx)
    simpa only [LieEquiv.trans_apply,Equiv.trans_apply,τ,Equiv.swap_apply_self] using he

/-- A reordering of coordinates on the same Levi Lie algebra. -/
def precompose (e : L ≃ₗ⁅ℂ⁆ L) : Realization L w where
  matrix := D.matrix.comp e.toLieHom
  inj := D.inj.comp e.injective
  support X := D.support (e X)
  onto := by
    intro U hU
    obtain ⟨x,hx⟩ := D.onto U hU
    refine ⟨e.symm x,?_⟩
    change D.matrix (e (e.symm x)) = _
    rw [e.apply_symm_apply,hx]

end Realization
end ClassicalFPP.PolarRestriction.Fibre
